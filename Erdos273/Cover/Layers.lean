import Erdos273.Cover.Assembly

namespace Erdos273

structure LayerEntry where
  exponents : List Nat
  depth : Nat
  modulus : Nat

def layerEntries (prev : List Factor) (f : Factor) : List LayerEntry :=
  (divisors prev).flatMap fun (as, m) =>
    ((List.range f.2).map (· + 1) |>.filter fun j => eligFast (m * f.1 ^ j)).map
      fun j => ⟨as, j, m * f.1 ^ j⟩

def LayerEntry.term (a : Nat → Nat) (f : Factor) (x : LayerEntry) : ProductTerm :=
  ⟨100 * f.1 ^ (f.2 - x.depth), x.exponents.map fun j => (j, a x.modulus)⟩

def LayerEntry.refTerm (f : Factor) (x : LayerEntry) : List Nat × Nat :=
  (x.exponents, f.1 ^ (f.2 - x.depth))

theorem termsFor_eq (prev : List Factor) (f : Factor) :
    (layerEntries prev f).map (LayerEntry.refTerm f) = termsFor prev f := by
  simp only [layerEntries, termsFor, List.map_flatMap]
  congr 1
  funext x
  cases x
  simp [List.map_map, Function.comp_def, LayerEntry.refTerm]

def layerEvents (a : Nat → Nat) : FibreEvents := fun prev f pr v =>
  (layerEntries prev f).any fun x =>
    actualMatch prev pr.reverse (x.term a f).tests && hit (f.1 ^ x.depth) (a x.modulus) v

private theorem layerEntries_mem {prev : List Factor} {f : Factor} {x : LayerEntry}
    (h : x ∈ layerEntries prev f) :
    ∃ as m j, (as,m) ∈ divisors prev ∧ 0 < j ∧ j ≤ f.2 ∧ eligFast (m * f.1 ^ j) = true ∧
      x = ⟨as, j, m * f.1 ^ j⟩ := by
  rw [layerEntries, List.mem_flatMap] at h
  obtain ⟨⟨as,m⟩, hd, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨j, h, he⟩ := h
  rw [List.mem_filter, List.mem_map] at h
  obtain ⟨⟨k, hk, rfl⟩, he'⟩ := h
  rw [List.mem_range] at hk
  exact ⟨as, m, k+1, hd, by omega, by omega, he', he.symm⟩

theorem divisor_depth_info (fs : List Factor) {as : List Nat} {m a : Nat}
    (h : (as,m) ∈ divisors fs) : boundedDepths fs (as.map fun j => (j,a)) ∧ as.length = fs.length := by
  induction fs generalizing as m with
  | nil =>
    simp [divisors] at h
    simp [h.1, boundedDepths]
  | cons f fs ih =>
    rw [divisors, List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨⟨bs,k⟩, hb, he⟩ := h
    have hlist := (Prod.mk.inj he).1
    subst as
    have ⟨hl, hl'⟩ := ih hb
    rw [List.mem_range] at hj
    simp [boundedDepths, hl, hl']; omega

theorem layerTerms_bounded (a : Nat → Nat) (prev : List Factor) (f : Factor) :
    ∀ t ∈ (layerEntries prev f).map (LayerEntry.term a f), boundedDepths prev t.tests := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  obtain ⟨as, m, j, hd, _, _, _, rfl⟩ := layerEntries_mem hx
  exact (divisor_depth_info prev hd).1

private theorem count_or_le' {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun v => p v || q v) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    simp only [List.countP_cons]
    cases hp : p v <;> cases hq : q v <;> simp <;> omega

private theorem count_any_le' {α β : Type} (ys : List α) (xs : List β) (p : α → β → Bool) :
    xs.countP (fun v => ys.any fun t => p t v) ≤ (ys.map fun t => xs.countP (p t)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (count_or_le' xs _ _) (Nat.add_le_add_left ih _)

private theorem sum_map_mono' {α : Type} (xs : List α) (g h : α → Nat)
    (hm : ∀ x ∈ xs, g x ≤ h x) : (xs.map g).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.add_le_add (hm x List.mem_cons_self) (ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)))

private theorem sum_map_mul {α : Type} (xs : List α) (g : α → Nat) (k : Nat) :
    (xs.map fun x => k * g x).sum = k * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add, ih]

/-- The mass charged to the actual fibre is at most the hinge of the sum
of all its active class sizes, with each size counted before overlaps. -/
theorem active_size (a : Nat → Nat) (prev : List Factor) (f : Factor) (hf : 2 ≤ f.1) (xs : List Nat) :
    100 * (List.range (base f)).countP (layerEvents a prev f xs.reverse) ≤
    prodSigma ((layerEntries prev f).map (LayerEntry.term a f)) (fun t => actualMatch prev xs t.tests) := by
  unfold layerEvents
  simp only [List.reverse_reverse]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (count_any_le' (layerEntries prev f) _ _))
  simp only [prodSigma, List.map_map]
  rw [← sum_map_mul]
  apply sum_map_mono'
  intro x hx
  obtain ⟨as,m,j,_,_,hle,_,rfl⟩ := layerEntries_mem hx
  change 100 * (List.range (base f)).countP (fun v => actualMatch prev xs _ && _) ≤ _
  have hprod : f.1 ^ j * f.1 ^ (f.2 - j) = base f := by rw [← Nat.pow_add, Nat.add_sub_of_le hle, base]
  have hp : 0 < f.1 ^ j := Nat.pow_pos (by omega)
  have hd : f.1 ^ j ∣ base f := ⟨_, hprod.symm⟩
  by_cases ha : actualMatch prev xs ((LayerEntry.mk as j (m * f.1 ^ j)).term a f).tests = true
  · simp only [Function.comp_def, ha, Bool.true_and, ↓reduceIte]
    rw [count_hit hp hd, ← hprod, Nat.mul_div_right _ hp]
    exact Nat.le_refl _
  · have hn : actualMatch prev xs ((LayerEntry.mk as j (m * f.1 ^ j)).term a f).tests = false :=
      Bool.eq_false_iff.mpr ha
    simp [hn]


private theorem sum_map_flatMap {α β : Type} (xs : List α) (g : α → List β) (h : β → Nat) :
    ((xs.flatMap g).map h).sum = (xs.map fun a => ((g a).map h).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.map_append, sum_append, ih]

theorem efRef_eq_depths (fs : List Factor) (g : List Nat → Nat) :
    efRef fs g = ((depths fs).map fun (vs,m) => m * g vs).sum := by
  induction fs generalizing g with
  | nil => simp [efRef, depths]
  | cons f fs ih =>
    rw [efRef, depths, sum_map_flatMap, wsum]
    congr 1
    apply List.map_eq_map_iff.mpr
    intro v _
    rw [ih, ← sum_map_mul]
    simp only [List.map_map]
    congr 1
    apply List.map_eq_map_iff.mpr; intro x _
    cases x
    simp [refWeight, Nat.mul_assoc]

theorem depths_length (fs : List Factor) {vs : List Nat} {m : Nat} (h : (vs,m) ∈ depths fs) :
    vs.length = fs.length := by
  induction fs generalizing vs m with
  | nil => simp [depths] at h; simp [h.1]
  | cons f fs ih =>
    rw [depths, List.mem_flatMap] at h
    obtain ⟨v, _, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨⟨xs,n⟩, hm, he⟩ := h
    have hxs := (Prod.mk.inj he).1
    subst vs
    simp [ih hm]

private theorem refMatch_eq_dominates (as vs : List Nat) (a : Nat) (he : as.length = vs.length) :
    refMatch vs (as.map fun x => (x,a)) = dominates as vs := by
  induction as generalizing vs with
  | nil => cases vs <;> simp_all [refMatch, dominates]
  | cons b bs ih =>
    cases vs with
    | nil => simp at he
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at he
      simp [refMatch, dominates, ih vs he]

private theorem sum_map_filter_indicator {α : Type} (xs : List α) (g : α → Nat) (p : α → Bool) :
    ((xs.filter p).map g).sum = (xs.map fun x => if p x then g x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih]

theorem ref_sigma_eq_active (a : Nat → Nat) (prev : List Factor) (f : Factor) (vs : List Nat)
    (hv : vs.length = prev.length) :
    prodSigma ((layerEntries prev f).map (LayerEntry.term a f)) (fun t => refMatch vs t.tests) =
      100 * (((termsFor prev f).filter fun (as,_) => dominates as vs).map Prod.snd).sum := by
  rw [← termsFor_eq, sum_map_filter_indicator, ← sum_map_mul]
  simp only [prodSigma, List.map_map]
  congr 1
  apply List.map_eq_map_iff.mpr
  intro x hx
  obtain ⟨as,m,j,hd,_,_,_,rfl⟩ := layerEntries_mem hx
  have hlen : as.length = vs.length := (divisor_depth_info prev (a := 0) hd).2.trans hv.symm
  simp only [Function.comp_def, LayerEntry.term, LayerEntry.refTerm, refMatch_eq_dominates as vs _ hlen]
  split <;> simp

theorem reference_charge_eq (a : Nat → Nat) (prev : List Factor) (f : Factor) :
    efRef prev (fun vs => prodSigma ((layerEntries prev f).map (LayerEntry.term a f))
      (fun t => refMatch vs t.tests) - delta f.1 * base f) = layer prev f (termsFor prev f) := by
  rw [efRef_eq_depths, layer]
  congr 1
  apply List.map_eq_map_iff.mpr
  intro x hx
  obtain ⟨vs,n⟩ := x
  dsimp only
  rw [show prodSigma ((layerEntries prev f).map (LayerEntry.term a f))
      (fun t => refMatch vs t.tests) = _ from ref_sigma_eq_active a prev f vs (depths_length prev hx)]

theorem layer_charge_le (a : Nat → Nat) (prev : List Factor) (f : Factor)
    (hp : ∀ q ∈ prev, 2 ≤ q.1) (hf : 2 ≤ f.1) :
    efActual (layerEvents a) prev [] [] (fun xs =>
      100 * (List.range (base f)).countP (layerEvents a prev f xs.reverse) - delta f.1 * base f) ≤
    layer prev f (termsFor prev f) := by
  rw [← reference_charge_eq a]
  refine Nat.le_trans ?_ (product_hinge_le (layerEvents a) _ prev [] [] _ hp (layerTerms_bounded a prev f))
  apply efActual_mono
  intro xs _
  exact Nat.sub_le_sub_right (active_size a prev f hf xs) _

#print axioms layer_charge_le


private def totalCovered (a : Nat → Nat) (fs : List Factor) : Nat :=
  efActual (layerEvents a) fs [] [] (fun xs => if coveredAlong (layerEvents a) fs [] [] xs then 1 else 0)

private def scoreStep (z : List Factor × Nat × Nat) (ft : Factor × LayerTerms) : List Factor × Nat × Nat :=
  (z.1 ++ [ft.1], z.2.1 * tail ft.1 0 + layer z.1 ft.1 ft.2, z.2.2 * tail ft.1 0)

private theorem denProd_snoc (fs : List Factor) (f : Factor) :
    denProd (fs ++ [f]) = denProd fs * tail f 0 := by
  induction fs with
  | nil => simp [denProd]
  | cons f' fs ih => simp [denProd, ih, Nat.mul_assoc]

private theorem score_step_bound (a : Nat → Nat) (prev fs : List Factor) (n d : Nat)
    (hp : ∀ f ∈ prev ++ fs, 2 ≤ f.1)
    (hn : totalCovered a prev ≤ n) (hd : denProd prev = d) :
    let z := (fs.zip (termsOfAux prev fs)).foldl scoreStep (prev,n,d)
    totalCovered a (prev ++ fs) ≤ z.2.1 ∧ denProd (prev ++ fs) = z.2.2 := by
  induction fs generalizing prev n d with
  | nil => simp [hn, hd]
  | cons f fs ih =>
    simp only [termsOfAux, List.zip_cons_cons, List.foldl_cons, scoreStep]
    have he : (prev ++ [f]) ++ fs = prev ++ f :: fs := by simp [List.append_assoc]
    rw [← he] at hp ⊢
    refine ih _ _ _ hp ?_ ?_
    · refine Nat.le_trans (coveredAlong_snoc (layerEvents a) prev f) ?_
      rw [Nat.mul_comm (tail f 0)]
      refine Nat.add_le_add (Nat.mul_le_mul_right _ hn) (layer_charge_le a prev f ?_ ?_)
      · intro t ht
        exact hp t (List.mem_append_left fs (List.mem_append_left [f] ht))
      · exact hp f (List.mem_append_left fs (List.mem_append_right prev List.mem_cons_self))
    · rw [denProd_snoc, hd]

theorem scalar_bounds_product (a : Nat → Nat) (fs : List Factor) (hp : ∀ f ∈ fs, 2 ≤ f.1) :
    totalCovered a fs ≤ (score fs).1 ∧ denProd fs = (score fs).2 := by
  simpa [score, scoreWith, termsOf, scoreStep] using score_step_bound a [] fs 0 1
    (by simpa using hp) (Nat.le_refl 0) rfl

/-- Any complete product cover has full distorted mass. Strict inequality
for the checked scalar implies a missing tuple for every residue assignment. -/
theorem scalar_excludes_product (a : Nat → Nat) (fs : List Factor)
    (hp : ∀ f ∈ fs, 2 ≤ f.1) (hs : (score fs).1 < (score fs).2) :
    ¬ ∀ xs ∈ tuples fs, coveredAlong (layerEvents a) fs [] [] xs = true := by
  intro hc
  have he : totalCovered a fs = denProd fs := by
    unfold totalCovered
    rw [← efActual_one (layerEvents a) fs [] []]
    apply efActual_congr
    intro xs hx
    simp [hc xs hx]
  obtain ⟨hle, hd⟩ := scalar_bounds_product a fs hp
  rw [he, hd] at hle
  omega

#print axioms scalar_excludes_product

end Erdos273
