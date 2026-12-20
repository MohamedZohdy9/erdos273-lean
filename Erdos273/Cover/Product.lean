import Erdos273.Cover.Distort

namespace Erdos273

theorem wsum_scale (w : Nat → Nat) (P k : Nat) (g : Nat → Nat) :
    wsum w P (fun v => k * g v) = k * wsum w P g := by
  induction P with
  | zero => simp [wsum]
  | succ P ih =>
    rw [wsum_succ, wsum_succ, ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (w P) k,
      Nat.mul_assoc]

theorem wsum_swap (w z : Nat → Nat) (P Q : Nat) (g : Nat → Nat → Nat) :
    wsum w P (fun v => wsum z Q (g v)) = wsum z Q (fun u => wsum w P (fun v => g v u)) := by
  induction P with
  | zero => simp [wsum, sum_map_zero]
  | succ P ih =>
    rw [wsum_succ, ih, ← wsum_scale, ← wsum_add]
    congr 1
    funext u
    rw [wsum_succ]

def efRef : List Factor → (List Nat → Nat) → Nat
  | [], g => g []
  | f :: fs, g => wsum (refWeight f) (f.2 + 1) (fun v => efRef fs (fun vs => g (v :: vs)))

/-- The conditional event determining the distortion of each fresh factor.
The factor prefix is in forward order, the value prefix in reverse order. -/
abbrev FibreEvents := List Factor → Factor → List Nat → Nat → Bool

def efActual (events : FibreEvents) : List Factor → List Factor → List Nat → (List Nat → Nat) → Nat
  | [], _, _, g => g []
  | f :: fs, prev, pr, g => wsum (fibreWeight (events prev f pr) (base f) (delta f.1)) (base f)
      (fun v => efActual events fs (prev ++ [f]) (v :: pr) (fun vs => g (v :: vs)))

theorem efRef_mono (fs : List Factor) {g h : List Nat → Nat} (hle : ∀ x, g x ≤ h x) :
    efRef fs g ≤ efRef fs h := by
  induction fs generalizing g h with
  | nil => exact hle []
  | cons f fs ih => exact wsum_mono (fun v => ih (fun vs => hle (v :: vs)))

theorem wsum_efRef_swap (w : Nat → Nat) (P : Nat) (fs : List Factor) (g : Nat → List Nat → Nat) :
    wsum w P (fun v => efRef fs (g v)) = efRef fs (fun ts => wsum w P (fun v => g v ts)) := by
  induction fs generalizing g with
  | nil => rfl
  | cons f fs ih =>
    simp only [efRef]
    rw [wsum_swap]
    congr 1
    funext u
    exact ih (fun v xs => g v (u :: xs))

/-- Conjunctive terms have one residue test per factor. Leaving a missing
entry at depth zero has the same meaning as an unrestricted coordinate. -/
structure ProductTerm where
  wt : Nat
  tests : List (Nat × Nat)

def ProductTerm.headDepth (t : ProductTerm) := (t.tests.headD (0,0)).1
def ProductTerm.headResidue (t : ProductTerm) := (t.tests.headD (0,0)).2

def trimTerm (t : ProductTerm) (enabled : Bool) : ProductTerm :=
  ⟨if enabled then t.wt else 0, t.tests.drop 1⟩

def actualHead (f : Factor) (v : Nat) (t : ProductTerm) : Bool :=
  hit (f.1 ^ t.headDepth) t.headResidue v

def refHead (v : Nat) (t : ProductTerm) : Bool := decide (t.headDepth ≤ v)

def actualMatch : List Factor → List Nat → List (Nat × Nat) → Bool
  | f :: fs, v :: vs, tests =>
    hit (f.1 ^ (tests.headD (0,0)).1) (tests.headD (0,0)).2 v &&
      actualMatch fs vs (tests.drop 1)
  | _, _, _ => true

def refMatch : List Nat → List (Nat × Nat) → Bool
  | v :: vs, tests => decide ((tests.headD (0,0)).1 ≤ v) && refMatch vs (tests.drop 1)
  | [], _ => true

def prodSigma (terms : List ProductTerm) (p : ProductTerm → Bool) : Nat :=
  (terms.map fun t => if p t then t.wt else 0).sum

theorem perm_sum_nat {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem fibre_hinge_le_unsorted (f : Factor) (hp : 2 ≤ f.1) (c : Nat → Bool)
    (ts : List ResidueTerm) (s θ : Nat) (hb : ∀ t ∈ ts, t.2.1 ≤ f.2) :
    wsum (fibreWeight c (base f) (delta f.1)) (base f)
      (fun v => CTerm.sigma (ts.map (asActual f)) s v - θ) ≤
    wsum (refWeight f) (f.2 + 1) (fun v => CTerm.sigma (ts.map asReference) s v - θ) := by
  let cmp : ResidueTerm → ResidueTerm → Bool := fun a b => decide (a.2.1 ≤ b.2.1)
  let sorted := ts.mergeSort cmp
  have hp' : sorted.Perm ts := List.mergeSort_perm ts cmp
  have hs : sorted.Pairwise (fun a b => a.2.1 ≤ b.2.1) := by
    have hl := List.sorted_mergeSort (le := cmp) (fun a b c ha hb => by
      simp [cmp] at ha hb ⊢; exact Nat.le_trans ha hb) (fun a b => by
      simp [cmp, Bool.or_eq_true]; omega) ts
    exact hl.imp fun h => of_decide_eq_true h
  have hfn (mapTerm : ResidueTerm → CTerm) :
      (fun v => CTerm.sigma (sorted.map mapTerm) s v - θ) =
      (fun v => CTerm.sigma (ts.map mapTerm) s v - θ) := by
    funext v
    simp only [CTerm.sigma, List.map_map]
    rw [perm_sum_nat (hp'.map _)]
  have h := fibre_hinge_le f hp c sorted s θ hs (fun t ht => hb t (hp'.mem_iff.mp ht))
  rw [hfn, hfn] at h
  exact h


/-- Verify that each coordinate test has legal depth. -/
def boundedDepths : List Factor → List (Nat × Nat) → Prop
  | [], _ => True
  | f :: fs, tests => (tests.headD (0,0)).1 ≤ f.2 ∧ boundedDepths fs (tests.drop 1)

private theorem sigma_trim (xs : List ProductTerm) (p : ProductTerm → Bool)
    (q : List (Nat × Nat) → Bool) :
    prodSigma xs (fun t => p t && q (t.tests.drop 1)) =
    prodSigma (xs.map fun t => trimTerm t (p t)) (fun t => q t.tests) := by
  simp only [prodSigma, List.map_map]
  congr 1
  apply List.map_eq_map_iff.mpr
  intro t _
  change (if p t && q (t.tests.drop 1) then t.wt else 0) =
    (if q (t.tests.drop 1) then (if p t then t.wt else 0) else 0)
  cases p t <;> cases q (t.tests.drop 1) <;> rfl

private def withSuffix (xs : List ProductTerm) (vs : List Nat) : List ResidueTerm :=
  xs.map fun t => (if refMatch vs (t.tests.drop 1) then t.wt else 0, t.headDepth, t.headResidue)

private theorem sigma_suffix_actual (f : Factor)
    (xs : List ProductTerm) (v : Nat) (vs : List Nat) :
    prodSigma (xs.map fun t => trimTerm t (actualHead f v t)) (fun t => refMatch vs t.tests) =
    CTerm.sigma ((withSuffix xs vs).map (asActual f)) 0 v := by
  simp only [prodSigma, CTerm.sigma, Nat.zero_add, withSuffix, List.map_map]
  congr 1
  apply List.map_eq_map_iff.mpr
  intro t _
  change (if refMatch vs (t.tests.drop 1) then (if actualHead f v t then t.wt else 0) else 0) =
    (if actualHead f v t then (if refMatch vs (t.tests.drop 1) then t.wt else 0) else 0)
  cases actualHead f v t <;> cases refMatch vs (t.tests.drop 1) <;> rfl

private theorem sigma_suffix_ref (xs : List ProductTerm) (u : Nat) (vs : List Nat) :
    CTerm.sigma ((withSuffix xs vs).map asReference) 0 u =
    prodSigma xs (fun t => refMatch (u :: vs) t.tests) := by
  simp only [prodSigma, CTerm.sigma, Nat.zero_add, withSuffix, List.map_map]
  congr 1
  apply List.map_eq_map_iff.mpr
  intro t _
  change (if refHead u t then (if refMatch vs (t.tests.drop 1) then t.wt else 0) else 0) =
    (if refHead u t && refMatch vs (t.tests.drop 1) then t.wt else 0)
  cases refHead u t <;> cases refMatch vs (t.tests.drop 1) <;> rfl

/-- Replace the original coordinates from last to first. The original weights
may depend on the full original prefix. The only independent coordinates
are those of the reference law. -/
theorem product_hinge_le (events : FibreEvents) (θ : Nat) (fs : List Factor)
    (prev : List Factor) (pr : List Nat) (xs : List ProductTerm)
    (hp : ∀ f ∈ fs, 2 ≤ f.1) (hb : ∀ t ∈ xs, boundedDepths fs t.tests) :
    efActual events fs prev pr (fun vs => prodSigma xs (fun t => actualMatch fs vs t.tests) - θ) ≤
      efRef fs (fun vs => prodSigma xs (fun t => refMatch vs t.tests) - θ) := by
  induction fs generalizing xs prev pr with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    let w := fibreWeight (events prev f pr) (base f) (delta f.1)
    let trim := fun v => xs.map (fun t => trimTerm t (actualHead f v t))
    have htrim (v : Nat) : (fun vs => prodSigma xs (fun t => actualMatch (f :: fs) (v :: vs) t.tests) - θ) =
        (fun vs => prodSigma (trim v) (fun t => actualMatch fs vs t.tests) - θ) := by
      funext vs
      exact congrArg (· - θ) (sigma_trim xs (actualHead f v) (actualMatch fs vs))
    have hs : ∀ v t, t ∈ trim v → boundedDepths fs t.tests := by
      intro v t ht
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact (hb t' ht').2
    change wsum w (base f) (fun v => efActual events fs (prev ++ [f]) (v :: pr) _) ≤ _
    refine @Nat.le_trans _ (wsum w (base f) (fun v =>
        efRef fs (fun vs => prodSigma (trim v) (fun t => refMatch vs t.tests) - θ))) _ ?_ ?_
    · apply wsum_mono
      intro v
      rw [htrim v]
      exact ih (prev ++ [f]) (v :: pr) (trim v) (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (hs v)
    · rw [wsum_efRef_swap, efRef]
      rw [wsum_efRef_swap]
      apply efRef_mono
      intro vs
      have hsuffix : ∀ t ∈ withSuffix xs vs, t.2.1 ≤ f.2 := by
        intro t ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact (hb t' ht').1
      have ha : (fun v => prodSigma (trim v) (fun t => refMatch vs t.tests) - θ) =
          (fun v => CTerm.sigma ((withSuffix xs vs).map (asActual f)) 0 v - θ) := by
        funext v
        rw [show prodSigma (trim v) (fun t => refMatch vs t.tests) = _ from
          sigma_suffix_actual f xs v vs]
      have hr : (fun v => CTerm.sigma ((withSuffix xs vs).map asReference) 0 v - θ) =
          (fun v => prodSigma xs (fun t => refMatch (v :: vs) t.tests) - θ) := by
        funext v
        rw [sigma_suffix_ref]
      rw [ha, ← hr]
      exact fibre_hinge_le_unsorted f (hp f List.mem_cons_self) _ (withSuffix xs vs) 0 θ hsuffix

#print axioms product_hinge_le

end Erdos273
