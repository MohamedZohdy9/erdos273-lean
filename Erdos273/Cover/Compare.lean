import Erdos273.Tails
import Erdos273.Cover.Tuples

/-!
Erdos273.Cover.Compare: the nested-indicator replacement.

The mathematical heart of the scalar soundness proof. On one coordinate with
weights `ws` (the stage multipliers, summing to `W`), tests `I_l` whose
weighted mass is capped by `tail a_l / D`, and nonnegative increments `γ_l`,
the hinge expectation is bounded by the nested reference law, where the
comparison is EXACT because the nested indicators activate contiguously.

Everything is integer arithmetic: `D = tail f 0` is the per-coordinate common
denominator, `tail f a / D = c·p⁻ᵃ` for `1 ≤ a ≤ e`, and the hinge is
`φ y = (y - δ')_+` with natural subtraction.
-/

namespace Erdos273

/-- Terms on one coordinate: increment weight, depth, test. -/
abbrev CTerm := Nat × Nat × (Nat → Bool)

namespace CTerm

def γ : CTerm → Nat := Prod.fst
def depth : CTerm → Nat := fun t => t.2.1
def test : CTerm → (Nat → Bool) := fun t => t.2.2

/-- Terms sorted by nondecreasing depth. -/
def SortedBy : List CTerm → Prop
  | [] => True
  | [_] => True
  | a :: b :: ts => a.depth ≤ b.depth ∧ SortedBy (b :: ts)

/-- The actual weighted sum at value `v`: `s + Σ γ_l·I_l(v)`. -/
def sigma (terms : List CTerm) (s : Nat) (v : Nat) : Nat :=
  s + (terms.map fun t => if t.test v then t.γ else 0).sum

/-- Partial maxima: `s_l = s + Σ_{b ≤ l} γ_b` (full prefix sums). -/
def prefixMax (terms : List CTerm) (s : Nat) : Nat :=
  s + (terms.map CTerm.γ).sum

end CTerm

/-- The hinge `φ(y) = (y - δ)_+` has monotone increments. -/
theorem hinge_incr_mono (δ γ : Nat) : ∀ {y y₀ : Nat}, y ≤ y₀ →
    (y + γ - δ) - (y - δ) ≤ (y₀ + γ - δ) - (y₀ - δ) := by
  intro y y₀ h
  omega

/-- Pointwise activation bound: the actual partial sum before term `l` never
exceeds the maximal prefix sum. -/
theorem sigma_prefix_le (terms : List CTerm) (s v : Nat) :
    CTerm.sigma (terms.take l) s v ≤ s + ((terms.take l).map CTerm.γ).sum := by
  unfold CTerm.sigma
  have : ∀ ts : List CTerm, (ts.map fun t => if t.test v then t.γ else 0).sum
      ≤ (ts.map CTerm.γ).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases h : (t.test v = true)
      · rw [if_pos h]; exact Nat.add_le_add_left ih _
      · rw [if_neg h]
        omega
  exact Nat.add_le_add_left (this _) s

end Erdos273

namespace Erdos273

/-- Hinge increments along the maximal prefix sums, as a list aligned with
the terms: entry `l` is `φ(s_{l+1}) - φ(s_l)` where `s_l = s + Σ_{b<l} γ_b`. -/
def deltas (δ : Nat) : List CTerm → Nat → List Nat
  | [], _ => []
  | t :: ts, s => ((s + t.γ - δ) - (s - δ)) :: deltas δ ts (s + t.γ)

/-- The activation-masked sum of a deltas list. -/
def actSum (terms : List CTerm) (ds : List Nat) (v : Nat) : Nat :=
  ((terms.zip ds).map fun (t, d) => if t.test v then d else 0).sum

theorem actSum_cons (t : CTerm) (ts : List CTerm) (d : Nat) (ds : List Nat) (v : Nat) :
    actSum (t :: ts) (d :: ds) v = (if t.test v then d else 0) + actSum ts ds v := by
  simp [actSum]

theorem sigma_cons (t : CTerm) (ts : List CTerm) (s v : Nat) :
    CTerm.sigma (t :: ts) s v = CTerm.sigma ts (s + if t.test v then t.γ else 0) v := by
  simp only [CTerm.sigma, List.map_cons, List.sum_cons]
  omega

theorem deltas_mono (δ : Nat) (ts : List CTerm) (v : Nat) {s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    actSum ts (deltas δ ts s₁) v ≤ actSum ts (deltas δ ts s₂) v := by
  induction ts generalizing s₁ s₂ with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    simp only [deltas, actSum, List.zip_cons_cons, List.map_cons, List.sum_cons]
    have hstep : (s₁ + t.γ - δ) - (s₁ - δ) ≤ (s₂ + t.γ - δ) - (s₂ - δ) :=
      hinge_incr_mono δ t.γ h
    have hrest := ih (Nat.add_le_add_right h t.γ)
    by_cases hv : (t.test v = true)
    · rw [if_pos hv, if_pos hv]
      exact Nat.add_le_add hstep hrest
    · rw [if_neg hv, if_neg hv]
      exact Nat.add_le_add (Nat.zero_le _) hrest

/-- Pointwise telescoping: the hinge of the actual sum is at most the hinge
of the base plus the activated increments along maximal prefix sums. -/
theorem phi_sigma_le (δ : Nat) (terms : List CTerm) (s v : Nat) :
    (CTerm.sigma terms s v - δ) ≤ (s - δ) + actSum terms (deltas δ terms s) v := by
  induction terms generalizing s with
  | nil => simp [CTerm.sigma, actSum]
  | cons t ts ih =>
    rw [sigma_cons]
    have hih := ih (s + if t.test v then t.γ else 0)
    have hmono : actSum ts (deltas δ ts (s + if t.test v then t.γ else 0)) v
        ≤ actSum ts (deltas δ ts (s + t.γ)) v := by
      apply deltas_mono
      have hge : (if t.test v then t.γ else 0) ≤ t.γ := by
        by_cases h : (t.test v = true)
        · rw [if_pos h]; exact Nat.le_refl _
        · rw [if_neg h]; exact Nat.zero_le _
      exact Nat.add_le_add_left hge s
    rw [show deltas δ (t :: ts) s = ((s + t.γ - δ) - (s - δ)) :: deltas δ ts (s + t.γ) from rfl,
      actSum_cons]
    have hhead : (if t.test v then (s + t.γ - δ) - (s - δ) else 0)
        = (s + (if t.test v then t.γ else 0) - δ) - (s - δ) := by
      cases t.test v <;> simp
    rw [hhead]
    omega

end Erdos273

namespace Erdos273

/-- Weighted sum of a value function over `range P`. -/
def wsum (w : Nat → Nat) (P : Nat) (g : Nat → Nat) : Nat :=
  ((List.range P).map fun v => w v * g v).sum

theorem wsum_mono {w : Nat → Nat} {P : Nat} {g₁ g₂ : Nat → Nat}
    (h : ∀ v, g₁ v ≤ g₂ v) : wsum w P g₁ ≤ wsum w P g₂ := by
  unfold wsum
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.map_append, List.map_append, Erdos273.sum_append, Erdos273.sum_append]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h P))

theorem wsum_add (w : Nat → Nat) (P : Nat) (g₁ g₂ : Nat → Nat) :
    wsum w P (fun v => g₁ v + g₂ v) = wsum w P g₁ + wsum w P g₂ := by
  unfold wsum
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.map_append,
      Erdos273.sum_append, Erdos273.sum_append, Erdos273.sum_append]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [ih, Nat.mul_add]
    omega

theorem wsum_const (w : Nat → Nat) (P : Nat) (c : Nat) :
    wsum w P (fun _ => c) = c * wsum w P (fun _ => 1) := by
  unfold wsum
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.map_append, List.map_append, Erdos273.sum_append, Erdos273.sum_append]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.mul_comm (w P) c]

theorem wsum_ite_const (w : Nat → Nat) (P d : Nat) (test : Nat → Bool) :
    wsum w P (fun v => if test v then d else 0)
      = d * wsum w P (fun v => if test v then 1 else 0) := by
  unfold wsum
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.map_append, List.map_append, Erdos273.sum_append,
      Erdos273.sum_append]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [ih]
    by_cases h : (test P = true)
    · rw [if_pos h, if_pos h, Nat.mul_one, Nat.mul_add, Nat.mul_comm d (w P)]
    · simp only [if_neg h, Nat.mul_zero, Nat.add_zero]

/-- Swap a weighted value sum with an activation-masked deltas sum. -/
theorem wsum_actSum_swap (w : Nat → Nat) (P : Nat) :
    ∀ (terms : List CTerm) (ds : List Nat),
    wsum w P (fun v => actSum terms ds v) =
    ((terms.zip ds).map fun (t, d) => d * wsum w P (fun v => if t.test v then 1 else 0)).sum := by
  intro terms ds
  induction terms generalizing ds with
  | nil => simp [actSum, wsum, sum_map_zero]
  | cons t ts ih =>
    cases ds with
    | nil => simp [actSum, wsum, sum_map_zero]
    | cons d ds =>
      have hfun : (fun v => actSum (t :: ts) (d :: ds) v)
          = (fun v => (if t.test v then d else 0) + actSum ts ds v) := by
        funext v
        exact actSum_cons t ts d ds v
      rw [hfun, wsum_add, ih]
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [wsum_ite_const]

/-- An ordered nested test family activates an initial segment at each value. -/
def Nested (v : Nat) : List CTerm → Prop
  | [] => True
  | t :: ts => (∀ u ∈ ts, u.test v = true → t.test v = true) ∧ Nested v ts

theorem sigma_eq_base (ts : List CTerm) (s v : Nat)
    (h : ∀ t ∈ ts, t.test v ≠ true) : CTerm.sigma ts s v = s := by
  rw [CTerm.sigma]
  have he : (ts.map fun t => if t.test v then t.γ else 0) = ts.map (fun _ => 0) := by
    apply List.map_eq_map_iff.mpr
    intro t ht
    exact if_neg (h t ht)
  rw [he, List.sum_map_const ts 0, Nat.zero_mul, Nat.add_zero]

theorem actSum_eq_zero (ts : List CTerm) (ds : List Nat) (v : Nat)
    (h : ∀ t ∈ ts, t.test v ≠ true) : actSum ts ds v = 0 := by
  induction ts generalizing ds with
  | nil => rfl
  | cons t ts ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      rw [actSum_cons, if_neg (h t List.mem_cons_self),
        ih ds (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem phi_sigma_eq_of_nested (δ : Nat) (ts : List CTerm) (s v : Nat)
    (hn : Nested v ts) : CTerm.sigma ts s v - δ = s - δ + actSum ts (deltas δ ts s) v := by
  induction ts generalizing s with
  | nil => simp [CTerm.sigma, actSum]
  | cons t ts ih =>
    rcases hn with ⟨h, hn⟩
    rw [sigma_cons, deltas, actSum_cons]
    by_cases ht : t.test v = true
    · simp only [if_pos ht]
      rw [ih _ hn]
      omega
    · have hz : ∀ u ∈ ts, u.test v ≠ true := fun u hu hut => ht (h u hu hut)
      simp only [if_neg ht, Nat.add_zero, Nat.zero_add]
      rw [sigma_eq_base ts s v hz, actSum_eq_zero _ _ _ hz, Nat.add_zero]

/-- Marginal domination suffices for hinge domination. No independence of the
actual tests is assumed. The reference tests must be nested. -/
theorem nested_comparison (δ s P Q : Nat) (w z : Nat → Nat)
    (ts us : List CTerm)
    (hshape : ts.map CTerm.γ = us.map CTerm.γ)
    (hweight : wsum w P (fun _ => 1) = wsum z Q (fun _ => 1))
    (hn : ∀ v, Nested v us)
    (hm : ∀ t u, (t, u) ∈ ts.zip us →
      wsum w P (fun v => if t.test v then 1 else 0) ≤
      wsum z Q (fun v => if u.test v then 1 else 0)) :
    wsum w P (fun v => CTerm.sigma ts s v - δ) ≤
    wsum z Q (fun v => CTerm.sigma us s v - δ) := by
  have hright : (fun v => CTerm.sigma us s v - δ) =
      (fun v => s - δ + actSum us (deltas δ us s) v) :=
    funext fun v => phi_sigma_eq_of_nested δ us s v (hn v)
  refine Nat.le_trans (wsum_mono (phi_sigma_le δ ts s)) ?_
  rw [hright, wsum_add, wsum_add, wsum_const w P (s - δ), wsum_const z Q (s - δ), hweight,
    wsum_actSum_swap, wsum_actSum_swap]
  apply Nat.add_le_add_left
  clear hright hn
  induction ts generalizing us s with
  | nil => simp [deltas]
  | cons t ts ih =>
    cases us with
    | nil => simp at hshape
    | cons u us =>
      have ⟨he, hes⟩ := List.cons.inj hshape
      simp only [deltas, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [← he]
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_left _ (hm t u List.mem_cons_self)
      · exact ih (s + t.γ) us hes (fun t' u' hh => hm t' u' (List.mem_cons_of_mem _ hh))

#print axioms phi_sigma_le
#print axioms phi_sigma_eq_of_nested
#print axioms nested_comparison

end Erdos273
