import Erdos273.Cover.Compare
import Erdos273.FilterSound

namespace Erdos273

/-- Give the first selected values up to `cap` units apiece until the budget
is exhausted. The index within the selected values is a prefix count. -/
def quotaWeight (c : Nat → Bool) (cap budget v : Nat) : Nat :=
  if c v then min cap (budget - cap * (List.range v).countP c) else 0

theorem quota_le_cap (c : Nat → Bool) (cap budget v : Nat) :
    quotaWeight c cap budget v ≤ cap := by
  unfold quotaWeight
  split <;> omega

theorem quota_zero {c : Nat → Bool} (cap budget v : Nat) (h : c v = false) :
    quotaWeight c cap budget v = 0 := by simp [quotaWeight, h]

theorem wsum_succ (w : Nat → Nat) (P : Nat) (g : Nat → Nat) :
    wsum w (P + 1) g = wsum w P g + w P * g P := by
  rw [wsum, wsum, List.range_succ, sum_map_append]
  simp

theorem wsum_weight_add (w z : Nat → Nat) (P : Nat) (g : Nat → Nat) :
    wsum (fun v => w v + z v) P g = wsum w P g + wsum z P g := by
  induction P with
  | zero => rfl
  | succ P ih =>
    rw [wsum_succ, wsum_succ, wsum_succ, ih, Nat.add_mul]
    omega

theorem quota_mass (c : Nat → Bool) (cap budget P : Nat) :
    wsum (quotaWeight c cap budget) P (fun _ => 1) =
    min budget (cap * (List.range P).countP c) := by
  induction P with
  | zero => simp [wsum]
  | succ P ih =>
    rw [wsum_succ, ih, Nat.mul_one, List.range_succ, List.countP_append]
    cases hc : c P with
    | false => simp [quotaWeight, hc]
    | true =>
      simp only [quotaWeight, hc, ↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add,
        Nat.mul_succ]
      omega

theorem countP_complement (c : Nat → Bool) (P : Nat) :
    (List.range P).countP (fun v => !c v) + (List.range P).countP c = P := by
  induction P with
  | zero => rfl
  | succ P ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    cases hc : c P <;> simp [hc] <;> omega

/-- Place as much mass as possible on uncovered points, then put the remainder
on covered points. This need not be uniform within either part. The scalar
argument uses only the per-point cap, normalization and covered mass. -/
def fibreWeight (covered : Nat → Bool) (P d v : Nat) : Nat :=
  let total := (100 - d) * P
  let free := 100 * (List.range P).countP (fun x => !covered x)
  quotaWeight (fun x => !covered x) 100 total v + quotaWeight covered 100 (total - free) v

theorem fibreWeight_le (covered : Nat → Bool) (P d v : Nat) :
    fibreWeight covered P d v ≤ 100 := by
  dsimp [fibreWeight]
  cases h : covered v with
  | false => rw [quota_zero _ _ _ h, Nat.add_zero]; apply quota_le_cap
  | true =>
    rw [quota_zero _ _ _ (show (!covered v) = false by simp [h]), Nat.zero_add]
    apply quota_le_cap

theorem fibreWeight_total (covered : Nat → Bool) (P d : Nat) :
    wsum (fibreWeight covered P d) P (fun _ => 1) = (100 - d) * P := by
  unfold fibreWeight
  rw [wsum_weight_add, quota_mass, quota_mass]
  have hc := countP_complement covered P
  have hs := congrArg (100 * ·) hc
  simp only [Nat.mul_add] at hs
  have hle : (100 - d) * P ≤ 100 * P := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  omega

theorem fibreWeight_covered (covered : Nat → Bool) (P d : Nat) (hd : d ≤ 100) :
    wsum (fibreWeight covered P d) P (fun v => if covered v then 1 else 0) =
    100 * (List.range P).countP covered - d * P := by
  have hfun : (fun v => fibreWeight covered P d v * (if covered v then 1 else 0)) =
      (fun v => quotaWeight covered 100
        ((100 - d) * P - 100 * (List.range P).countP (fun x => !covered x)) v * 1) := by
    funext v
    cases hv : covered v with
    | false => simp [hv, quotaWeight]
    | true => simp [hv, quotaWeight, fibreWeight]
  rw [wsum, hfun, ← wsum, quota_mass]
  have hc := countP_complement covered P
  have hs := congrArg (100 * ·) hc
  simp only [Nat.mul_add] at hs
  have hm := Nat.mul_sub_right_distrib 100 d P
  have hle := Nat.mul_le_mul_right P hd
  omega

theorem wsum_indicator_le (w : Nat → Nat) (P cap : Nat) (c : Nat → Bool)
    (hw : ∀ v, w v ≤ cap) :
    wsum w P (fun v => if c v then 1 else 0) ≤ cap * (List.range P).countP c := by
  induction P with
  | zero => simp [wsum]
  | succ P ih =>
    rw [wsum_succ, List.range_succ, List.countP_append]
    cases hc : c P with
    | false => simpa [hc] using ih
    | true =>
      simp only [hc, ↓reduceIte, Nat.mul_zero, List.countP_cons, List.countP_nil, Nat.zero_add,
        Nat.mul_succ]
      exact Nat.add_le_add ih (hw P)

def refWeight (f : Factor) (v : Nat) : Nat := tail f v - tail f (v + 1)

theorem refWeight_telescope (f : Factor) (hp : 2 ≤ f.1) (j N : Nat) :
    wsum (refWeight f) N (fun v => if j ≤ v then 1 else 0) + tail f (max j N) = tail f j := by
  induction N with
  | zero => simp [wsum]
  | succ N ih =>
    rw [wsum_succ]
    by_cases hj : j ≤ N
    · simp only [if_pos hj, Nat.mul_one, Nat.max_eq_right (show j ≤ N + 1 by omega)]
      rw [Nat.max_eq_right hj] at ih
      have hs := tail_step f hp N
      unfold refWeight at ih ⊢
      omega
    · simp only [if_neg hj, Nat.mul_zero, Nat.add_zero,
        Nat.max_eq_left (show N + 1 ≤ j by omega)]
      rw [Nat.max_eq_left (show N ≤ j by omega)] at ih
      exact ih

theorem refWeight_tail (f : Factor) (hp : 2 ≤ f.1) {j : Nat} (hj : j ≤ f.2 + 1) :
    wsum (refWeight f) (f.2 + 1) (fun v => if j ≤ v then 1 else 0) = tail f j := by
  have ht := refWeight_telescope f hp j (f.2 + 1)
  rw [Nat.max_eq_right hj, show tail f (f.2 + 1) = 0 by simp [tail], Nat.add_zero] at ht
  exact ht

theorem refWeight_total (f : Factor) (hp : 2 ≤ f.1) :
    wsum (refWeight f) (f.2 + 1) (fun _ => 1) = tail f 0 := by
  simpa using refWeight_tail f hp (j := 0) (Nat.zero_le _)

/-- Every residue test of depth `j` has at most the reference tail mass.
Depth zero is the whole fibre and uses normalization, not the pointwise cap. -/
theorem fibre_congruence_le (f : Factor) (hp : 2 ≤ f.1) (c : Nat → Bool)
    {j : Nat} (hj : j ≤ f.2) (r : Nat) :
    wsum (fibreWeight c (base f) (delta f.1)) (base f)
      (fun v => if hit (f.1 ^ j) r v then 1 else 0) ≤ tail f j := by
  by_cases hz : j = 0
  · subst j
    simpa [hit, tail, Nat.mod_one] using (Nat.le_of_eq (fibreWeight_total c (base f) (delta f.1)))
  · have hprod : f.1 ^ j * f.1 ^ (f.2 - j) = base f := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hj, base]
    have hdiv : f.1 ^ j ∣ base f := ⟨_, hprod.symm⟩
    have hpos : 0 < f.1 ^ j := Nat.pow_pos (by omega)
    refine Nat.le_trans (wsum_indicator_le _ _ _ _ (fibreWeight_le c _ _)) ?_
    rw [count_hit hpos hdiv, ← hprod, Nat.mul_div_right _ hpos,
      show tail f j = 100 * f.1 ^ (f.2 - j) by simp [tail, hz, hj]]
    exact Nat.le_refl _

/-- Weight, depth and residue of one test in a given fibre. -/
abbrev ResidueTerm := Nat × Nat × Nat

def asActual (f : Factor) (t : ResidueTerm) : CTerm :=
  (t.1, t.2.1, hit (f.1 ^ t.2.1) t.2.2)

def asReference (t : ResidueTerm) : CTerm := (t.1, t.2.1, fun v => decide (t.2.1 ≤ v))

theorem nested_reference (v : Nat) (ts : List ResidueTerm)
    (hs : ts.Pairwise (fun a b => a.2.1 ≤ b.2.1)) : Nested v (ts.map asReference) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨hnext, hrest⟩ := List.pairwise_cons.mp hs
    refine ⟨?_, ih hrest⟩
    intro u hu hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    change decide (a.2.1 ≤ v) = true at hv
    change decide (t.2.1 ≤ v) = true
    exact decide_eq_true (Nat.le_trans (hnext a ha) (of_decide_eq_true hv))

private theorem mem_zip_self {α : Type} {xs : List α} {a b : α}
    (h : (a,b) ∈ xs.zip xs) : a = b ∧ a ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; exact ⟨rfl, List.mem_cons_self⟩
    · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-- A concrete conditional comparison. In a fibre, arbitrary residue tests
of bounded depth are dominated by the nested depth tests in the reference
law, even though the residue tests can overlap in any way. -/
theorem fibre_hinge_le (f : Factor) (hp : 2 ≤ f.1) (c : Nat → Bool)
    (ts : List ResidueTerm) (s θ : Nat)
    (hs : ts.Pairwise (fun a b => a.2.1 ≤ b.2.1))
    (hb : ∀ t ∈ ts, t.2.1 ≤ f.2) :
    wsum (fibreWeight c (base f) (delta f.1)) (base f)
      (fun v => CTerm.sigma (ts.map (asActual f)) s v - θ) ≤
    wsum (refWeight f) (f.2 + 1) (fun v => CTerm.sigma (ts.map asReference) s v - θ) := by
  apply nested_comparison θ s
  · simp only [List.map_map]
    rfl
  · rw [fibreWeight_total, refWeight_total f hp]
    simp [tail]
  · exact fun v => nested_reference v ts hs
  · intro t u hpair
    rw [List.zip_map] at hpair
    obtain ⟨⟨a,b⟩, hab, htu⟩ := List.mem_map.mp hpair
    obtain ⟨rfl, ha⟩ := mem_zip_self hab
    obtain ⟨ht, hu⟩ := Prod.mk.inj htu
    subst t; subst u
    simp only [asActual, asReference, CTerm.test, decide_eq_true_eq]
    rw [refWeight_tail f hp (Nat.le_succ_of_le (hb a ha))]
    exact fibre_congruence_le f hp c (hb a ha) a.2.2

#print axioms fibre_hinge_le
#print axioms fibreWeight_le
#print axioms fibreWeight_total
#print axioms fibreWeight_covered
#print axioms fibre_congruence_le
#print axioms refWeight_tail

end Erdos273
