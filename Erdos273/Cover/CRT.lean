import Erdos273.Cover.Layers

namespace Erdos273

private theorem gcd_prime_dvd {p d : Nat} (hp : Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  have hle := Nat.le_of_dvd (show 0 < p by have := hp.1; omega) hd
  by_cases h : 2 ≤ d
  · by_cases hh : d = p
    · exact Or.inr hh
    · exact False.elim (hp.2 d h (by omega) hd)
  · have hpos := Nat.pos_of_dvd_of_pos hd (show 0 < p by have := hp.1; omega)
    exact Or.inl (by omega)

theorem gcd_of_distinct_primes {p q : Nat} (hp : Prime p) (hq : Prime q) (hn : p ≠ q) : p.gcd q = 1 := by
  rcases gcd_prime_dvd hp (Nat.gcd_dvd_left p q) with h | h
  · exact h
  · rcases gcd_prime_dvd hq (Nat.gcd_dvd_right p q) with hm | hm
    · exact hm
    · exact False.elim (hn (h.symm.trans hm))

theorem gcd_base_fprod {f : Factor} {fs : List Factor} (hf : Prime f.1)
    (hp : ∀ g ∈ fs, Prime g.1) (hne : ∀ g ∈ fs, f.1 ≠ g.1) : (base f).gcd (fprod fs) = 1 := by
  induction fs with
  | nil => simp [fprod]
  | cons g fs ih =>
    have hh : (base f).gcd (base g) = 1 := Nat.pow_gcd_pow_of_gcd_eq_one
      (gcd_of_distinct_primes hf (hp g List.mem_cons_self) (hne g List.mem_cons_self))
    change (base f).gcd (base g * fprod fs) = 1
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one hh]
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (fun q hq => hne q (List.mem_cons_of_mem _ hq))

private theorem dvd_prod_of_gcd_one {m n d : Nat} (hg : m.gcd n = 1) (hm : m ∣ d) (hn : n ∣ d) : m * n ∣ d := by
  have he : m.lcm n = m * n := by simp [Nat.lcm_eq_mul_div, hg]
  exact he ▸ Nat.lcm_dvd hm hn

private theorem dvd_of_mod_eq {x y m : Nat} (h : x % m = y % m) : m ∣ y - x := by
  by_cases hxy : x ≤ y
  · have h1 := Nat.dvd_sub_mod (n := m) x
    have h2 := Nat.dvd_sub_mod (n := m) y
    have h3 := Nat.dvd_sub h2 h1
    have hx := Nat.mod_le x m
    have hy := Nat.mod_le y m
    have he : y - y % m - (x - x % m) = y - x := by omega
    exact he ▸ h3
  · have he : y - x = 0 := by omega
    rw [he]; exact Nat.dvd_zero _

/-- Map a representative to its residues in the prime-power coordinates. -/
def coords (fs : List Factor) (n : Nat) : List Nat := fs.map fun f => n % base f

theorem coords_valid {fs : List Factor} (hp : ∀ f ∈ fs, Prime f.1) (n : Nat) : coords fs n ∈ tuples fs := by
  apply mem_tuples.mpr
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := (hp f List.mem_cons_self).1
    exact ⟨n % base f, coords fs n, rfl, Nat.mod_lt _ (Nat.pow_pos (by omega)),
      ih (fun g hg => hp g (List.mem_cons_of_mem _ hg))⟩

private theorem fprod_dvd_sub {fs : List Factor} (hp : ∀ f ∈ fs, Prime f.1)
    (hn : fs.Pairwise (fun f g => f.1 ≠ g.1)) {x y : Nat}
    (h : coords fs x = coords fs y) : fprod fs ∣ y - x := by
  induction fs with
  | nil => simp [fprod]
  | cons f fs ih =>
    have ⟨hne,hrest⟩ := List.pairwise_cons.mp hn
    have hp' : ∀ g ∈ fs, Prime g.1 := fun g hg => hp g (List.mem_cons_of_mem _ hg)
    obtain ⟨hm,ht⟩ := List.cons.inj h
    exact dvd_prod_of_gcd_one (gcd_base_fprod (hp f List.mem_cons_self) hp' hne)
      (dvd_of_mod_eq hm) (ih hp' hrest ht)

private theorem coords_injective_on_period {fs : List Factor} (hp : ∀ f ∈ fs, Prime f.1)
    (hn : fs.Pairwise (fun f g => f.1 ≠ g.1)) {x y : Nat}
    (hx : x < fprod fs) (hy : y < fprod fs) (he : coords fs x = coords fs y) : x = y := by
  by_cases hxy : x < y
  · have hh := Nat.le_of_dvd (show 0 < y - x by omega) (fprod_dvd_sub hp hn he)
    omega
  · by_cases hyx : y < x
    · have hh := Nat.le_of_dvd (show 0 < x - y by omega) (fprod_dvd_sub hp hn he.symm)
      omega
    · omega

theorem coords_surjective {fs : List Factor} (hp : ∀ f ∈ fs, Prime f.1)
    (hn : fs.Pairwise (fun f g => f.1 ≠ g.1)) {xs : List Nat} (hx : xs ∈ tuples fs) :
    ∃ n < fprod fs, coords fs n = xs := by
  let image := (List.range (fprod fs)).map (coords fs)
  have hm : ∀ t ∈ image, t ∈ tuples fs := by
    intro t ht
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp ht
    exact coords_valid hp n
  have hl : image.length = (tuples fs).length := by simp [image, tuples_length]
  have hd : image.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.nodup_range.imp_of_mem
    intro n m hn' hm' hne he
    exact hne (coords_injective_on_period hp hn (List.mem_range.mp hn') (List.mem_range.mp hm') he)
  have hmem : xs ∈ image := by
    by_cases hnot : xs ∈ image
    · exact hnot
    exfalso
    have hsub : ∀ x ∈ image, x ∈ (tuples fs).erase xs := by
      intro x hi
      exact (List.mem_erase_of_ne (show x ≠ xs by rintro rfl; contradiction)).mpr (hm x hi)
    have hh := nodup_length_le hd hsub
    rw [List.length_erase_of_mem hx, ← hl] at hh
    have hpos := List.length_pos_of_mem hx
    omega
  obtain ⟨n,hn',he⟩ := List.mem_map.mp hmem
  exact ⟨n, List.mem_range.mp hn',he⟩

#print axioms coords_surjective


private theorem gcd_le_left_dvd {a b x y : Nat} (ha : a ∣ x) (hb : b ∣ y) : a.gcd b ∣ x.gcd y :=
  Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a b) ha) (Nat.dvd_trans (Nat.gcd_dvd_right a b) hb)

private theorem dvd_prime_pow {p d e : Nat} (hp : Prime p) (hd : d ∣ p ^ e) :
    ∃ j ≤ e, p ^ j = d := by
  induction e generalizing d with
  | zero =>
    have h : d ∣ 1 := hd
    exact ⟨0, Nat.le_refl _, (Nat.dvd_one.mp h).symm⟩
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at hd
    rcases gcd_prime_dvd hp (Nat.gcd_dvd_right d p) with hg | hg
    · have h := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd
      rw [hg, Nat.one_mul] at h
      obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, he⟩
    · have hd' : p ∣ d := hg ▸ Nat.gcd_dvd_left d p
      obtain ⟨d',rfl⟩ := hd'
      have hh := Nat.dvd_of_mul_dvd_mul_left (show 0 < p by have := hp.1; omega) hd
      obtain ⟨j,hj,rfl⟩ := ih hh
      exact ⟨j+1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem divisor_complete {fs : List Factor} (hp : ∀ f ∈ fs, Prime f.1)
    (hn : fs.Pairwise (fun f g => f.1 ≠ g.1)) {d : Nat} (hd : d ∣ fprod fs) :
    ∃ as, (as,d) ∈ divisors fs := by
  induction fs generalizing d with
  | nil =>
    have he : d = 1 := Nat.dvd_one.mp hd
    subst d
    exact ⟨[], List.mem_cons_self⟩
  | cons f fs ih =>
    have hf := hp f List.mem_cons_self
    obtain ⟨hne, hrest⟩ := List.pairwise_cons.mp hn
    have hp' : ∀ q ∈ fs, Prime q.1 := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    let a := d.gcd (base f)
    let b := d.gcd (fprod fs)
    have ha : a ∣ d := Nat.gcd_dvd_left _ _
    have hb : b ∣ d := Nat.gcd_dvd_left _ _
    have haq : a ∣ base f := Nat.gcd_dvd_right _ _
    have hbq : b ∣ fprod fs := Nat.gcd_dvd_right _ _
    have hg := gcd_base_fprod hf hp' hne
    have hab : a.gcd b = 1 := Nat.dvd_one.mp (hg ▸ gcd_le_left_dvd haq hbq)
    have he : d = a * b := Nat.dvd_antisymm (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hd)
      (dvd_prod_of_gcd_one hab ha hb)
    obtain ⟨j,hj,hj'⟩ := dvd_prime_pow hf haq
    obtain ⟨as,ha'⟩ := ih hp' hrest hbq
    refine ⟨j :: as, ?_⟩
    rw [divisors, List.mem_flatMap]
    exact ⟨j, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨(as,b), ha', by simp [he, hj']⟩⟩

theorem divisor_sound (fs : List Factor) {as : List Nat} {m : Nat} (h : (as,m) ∈ divisors fs) : m ∣ fprod fs := by
  induction fs generalizing as m with
  | nil =>
    simp [divisors] at h
    simp [h.2, fprod]
  | cons f fs ih =>
    simp only [divisors, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨j,hj,⟨xs,n⟩,hh,he⟩ := h
    have hm := (Prod.mk.inj he).2
    change f.1 ^ j * n = m at hm
    rw [← hm, fprod]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (ih hh)

/-- For each enumerated divisor, congruence modulo that divisor implies every
coordinate test on the CRT image. -/
theorem hit_implies_actual {fs : List Factor} {as : List Nat} {m n r : Nat}
    (hd : (as,m) ∈ divisors fs) (hh : hit m r n = true) :
    actualMatch fs (coords fs n) (as.map fun j => (j,r)) = true := by
  induction fs generalizing as m with
  | nil => rfl
  | cons f fs ih =>
    simp only [divisors, List.mem_flatMap, List.mem_range, List.mem_map] at hd
    obtain ⟨j,hj,⟨js,k⟩,hk,he⟩ := hd
    have ⟨ha, hm⟩ := Prod.mk.inj he
    change j :: js = as at ha
    change f.1 ^ j * k = m at hm
    subst as m
    have hj' : f.1 ^ j ∣ base f := Nat.pow_dvd_pow _ (by omega)
    have hmod : n % (f.1 ^ j * k) = r % (f.1 ^ j * k) := by simpa [hit] using hh
    have h1 := congrArg (· % (f.1 ^ j)) hmod
    have h2 := congrArg (· % k) hmod
    dsimp only at h1 h2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)] at h1
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)] at h2
    have ht := ih hk (show hit k r n = true by simpa [hit] using h2)
    have hx : hit (f.1 ^ j) r (n % base f) = true := by
      simp only [hit, beq_iff_eq, Nat.mod_mod_of_dvd _ hj']
      exact h1
    change (hit (f.1 ^ j) r (n % base f) && actualMatch fs (coords fs n) (js.map fun j => (j,r))) = true
    rw [hx, ht]; rfl

#print axioms divisor_complete
#print axioms hit_implies_actual


private theorem divisors_snoc {fs : List Factor} {f : Factor} {as : List Nat} {m : Nat}
    (h : (as,m) ∈ divisors (fs ++ [f])) :
    ∃ bs k j, (bs,k) ∈ divisors fs ∧ j ≤ f.2 ∧ as = bs ++ [j] ∧ m = k * f.1 ^ j := by
  induction fs generalizing as m with
  | nil =>
    simp only [List.nil_append, divisors, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨j,hj,⟨xs,k⟩,hm,he⟩ := h
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl,rfl⟩ := hm
    have ⟨ha,hb⟩ := Prod.mk.inj he
    exact ⟨[],1,j,List.mem_cons_self,by omega,ha.symm,by simpa using hb.symm⟩
  | cons g fs ih =>
    simp only [List.cons_append, divisors, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i,hi,⟨xs,k⟩,hk,he⟩ := h
    obtain ⟨bs,b,j,hb,hj,rfl,rfl⟩ := ih hk
    obtain ⟨ha, hm⟩ := Prod.mk.inj he
    refine ⟨i :: bs, g.1 ^ i * b, j, ?_, hj, ha.symm, ?_⟩
    · simp only [divisors, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨i, hi, (bs,b), hb, rfl⟩
    · exact hm.symm.trans (Nat.mul_assoc _ _ _).symm

private theorem list_snoc_induction {α : Type} {P : List α → Prop}
    (hn : P []) (hs : ∀ xs a, P xs → P (xs ++ [a])) (xs : List α) : P xs := by
  suffices h : ∀ ys : List α, P ys.reverse from by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => exact hn
  | cons a ys ih => rw [List.reverse_cons]; exact hs _ _ ih

private theorem divisor_hit_covered (fs : List Factor) (a : Nat → Nat) (n : Nat) :
    (∀ f ∈ fs, Prime f.1) → ∀ {ex : List Nat} {m : Nat}, (ex,m) ∈ divisors fs → eligible m → hit m (a m) n = true →
      coveredAlong (layerEvents a) fs [] [] (coords fs n) = true := by
  induction fs using list_snoc_induction with
  | hn =>
    intro _ ex m h he _
    simp [divisors] at h
    have := he.1
    omega
  | hs fs f ih =>
    intro hp ex m h he hhit
    obtain ⟨bs,k,j,hd,hj,rfl,rfl⟩ := divisors_snoc h
    have hcoords : coords (fs ++ [f]) n = coords fs n ++ [n % base f] := by simp [coords]
    rw [hcoords]
    have hp' : ∀ q ∈ fs, Prime q.1 := fun q hq => hp q (List.mem_append_left [f] hq)
    have hv := coords_valid hp' n
    rw [coveredAlong_append (layerEvents a) fs [f] [] [] hv [n % base f]]
    by_cases hj0 : j = 0
    · subst j
      simp only [Nat.pow_zero, Nat.mul_one] at he hhit
      rw [ih hp' hd he hhit, Bool.true_or]
    · simp only [List.nil_append, List.append_nil, coveredAlong, Bool.or_false]
      apply Bool.or_eq_true_iff.mpr
      right
      apply List.any_eq_true.mpr
      have hentry : LayerEntry.mk bs j (k * f.1 ^ j) ∈ layerEntries fs f := by
        rw [layerEntries, List.mem_flatMap]
        refine ⟨(bs,k), hd, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
        rw [List.mem_filter, List.mem_map]
        exact ⟨⟨j-1, List.mem_range.mpr (by omega), by omega⟩, (eligFast_iff _).mpr he⟩
      refine ⟨_, hentry, ?_⟩
      apply Bool.and_eq_true_iff.mpr
      have hk : k ∣ k * f.1 ^ j := Nat.dvd_mul_right _ _
      have hm : f.1 ^ j ∣ k * f.1 ^ j := Nat.dvd_mul_left _ _
      have hh : n % (k * f.1 ^ j) = a (k * f.1 ^ j) % (k * f.1 ^ j) := by simpa [hit] using hhit
      have hkm := congrArg (· % k) hh
      have hmm := congrArg (· % (f.1 ^ j)) hh
      dsimp only at hkm hmm
      rw [Nat.mod_mod_of_dvd _ hk, Nat.mod_mod_of_dvd _ hk] at hkm
      rw [Nat.mod_mod_of_dvd _ hm, Nat.mod_mod_of_dvd _ hm] at hmm
      constructor
      · simpa [LayerEntry.term] using hit_implies_actual hd (show hit k (a (k * f.1 ^ j)) n = true by simpa [hit] using hkm)
      · simpa [hit, Nat.mod_mod_of_dvd _ (show f.1 ^ j ∣ base f from Nat.pow_dvd_pow _ hj)] using hmm


/-- The checked scalar rules out a complete period cover when its factors
are distinct primes and their powers multiply to the period. -/
theorem scalar_excludes_period (a : Nat → Nat) (fs : List Factor)
    (hp : ∀ f ∈ fs, Prime f.1) (hn : fs.Pairwise (fun f g => f.1 ≠ g.1))
    (hs : (score fs).1 < (score fs).2) (hL : 0 < fprod fs) :
    ¬ CoversPeriod (fprod fs) a := by
  intro hc
  apply scalar_excludes_product a fs (fun f hf => (hp f hf).1) hs
  intro xs hx
  obtain ⟨n, hn', rfl⟩ := coords_surjective hp hn hx
  obtain ⟨m, hm, hh⟩ := List.any_eq_true.mp (hc n hn')
  obtain ⟨he, hd⟩ := (mem_pool_iff hL).mp hm
  obtain ⟨as, ha⟩ := divisor_complete hp hn hd
  exact divisor_hit_covered fs a n hp ha he hh

theorem ascending_pairwise (ns : List Nat) (h : ascending ns = true) : ns.Pairwise (· < ·) := by
  induction ns with
  | nil => exact List.Pairwise.nil
  | cons a ns ih =>
    cases ns with
    | nil => simp
    | cons b ns =>
      obtain ⟨hab,hrest⟩ := Bool.and_eq_true_iff.mp h
      have hlt : a < b := of_decide_eq_true hab
      have hpair := ih hrest
      apply List.pairwise_cons.mpr
      refine ⟨?_,hpair⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact hlt
      · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hpair).1 x ht)

private theorem fprod_foldl (fs : List Factor) (n : Nat) :
    (fs.foldl (fun n f => n * base f) n) = n * fprod fs := by
  induction fs generalizing n with
  | nil => simp [fprod]
  | cons f fs ih => rw [List.foldl_cons, ih, Nat.mul_assoc, fprod]; rfl

theorem row_excludes_period {r : Row} {bound : Nat} (hr : r.ValidAt bound) (a : Nat → Nat) : ¬ CoversPeriod r.period a := by
  have hscore := Row.score_eq hr
  obtain ⟨hpos, _, _, hsort, hf, hp, _, _, _, hlt⟩ := hr
  have hp' : fprod r.factors = r.period := by rwa [fprod_foldl, Nat.one_mul] at hp
  have hf' : ∀ f ∈ r.factors, Prime f.1 := fun f hm =>
    (fastPrime_iff _).mp ((Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hf) f hm)).1)
  have hnd : r.factors.Pairwise (fun f g => f.1 ≠ g.1) :=
    (List.pairwise_map.mp (ascending_pairwise _ hsort)).imp fun h => Nat.ne_of_lt h
  have hs : (score r.factors).1 < (score r.factors).2 := by rw [hscore]; exact hlt
  rw [← hp']
  exact scalar_excludes_period a r.factors hf' hnd hs (hp'.symm ▸ hpos)

#print axioms scalar_excludes_period
#print axioms row_excludes_period

end Erdos273
