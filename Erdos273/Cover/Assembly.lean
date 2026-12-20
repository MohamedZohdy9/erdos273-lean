import Erdos273.Cover.Product

namespace Erdos273

def denProd : List Factor → Nat
  | [] => 1
  | f :: fs => tail f 0 * denProd fs

theorem efActual_mono (events : FibreEvents) (fs prev : List Factor) (pr : List Nat)
    {g h : List Nat → Nat} (hle : ∀ x ∈ tuples fs, g x ≤ h x) :
    efActual events fs prev pr g ≤ efActual events fs prev pr h := by
  induction fs generalizing prev pr g h with
  | nil => exact hle [] List.mem_cons_self
  | cons f fs ih =>
    have wmono : ∀ w P g h, (∀ v < P, g v ≤ h v) → wsum w P g ≤ wsum w P h := by
      intro w P g h hh
      induction P with
      | zero => exact Nat.le_refl _
      | succ P ip =>
        rw [wsum_succ, wsum_succ]
        exact Nat.add_le_add (ip (fun v hv => hh v (by omega))) (Nat.mul_le_mul_left _ (hh P (by omega)))
    apply wmono
    intro v hv
    apply ih
    intro xs hx
    exact hle (v :: xs) (List.mem_flatMap_of_mem (List.mem_range.mpr hv) (List.mem_map_of_mem hx))

theorem efActual_congr (events : FibreEvents) (fs prev : List Factor) (pr : List Nat)
    {g h : List Nat → Nat} (he : ∀ x ∈ tuples fs, g x = h x) :
    efActual events fs prev pr g = efActual events fs prev pr h :=
  Nat.le_antisymm (efActual_mono events fs prev pr (fun x hx => Nat.le_of_eq (he x hx)))
    (efActual_mono events fs prev pr (fun x hx => Nat.le_of_eq (he x hx).symm))

theorem efActual_add (events : FibreEvents) (fs prev : List Factor) (pr : List Nat) (g h : List Nat → Nat) :
    efActual events fs prev pr (fun xs => g xs + h xs) =
    efActual events fs prev pr g + efActual events fs prev pr h := by
  induction fs generalizing prev pr g h with
  | nil => rfl
  | cons f fs ih =>
    simp only [efActual]
    rw [← wsum_add]
    congr 1
    funext v
    exact ih _ _ _ _

theorem efActual_scale (events : FibreEvents) (fs prev : List Factor) (pr : List Nat) (k : Nat)
    (g : List Nat → Nat) : efActual events fs prev pr (fun xs => k * g xs) =
    k * efActual events fs prev pr g := by
  induction fs generalizing prev pr g with
  | nil => rfl
  | cons f fs ih =>
    simp only [efActual]
    rw [← wsum_scale]
    congr 1
    funext v
    exact ih _ _ _

theorem efActual_one (events : FibreEvents) (fs prev : List Factor) (pr : List Nat) :
    efActual events fs prev pr (fun _ => 1) = denProd fs := by
  induction fs generalizing prev pr with
  | nil => rfl
  | cons f fs ih =>
    simp only [efActual, denProd, ih]
    rw [wsum_const, fibreWeight_total, Nat.mul_comm]
    simp [tail]

theorem efActual_const (events : FibreEvents) (fs prev : List Factor) (pr : List Nat) (k : Nat) :
    efActual events fs prev pr (fun _ => k) = k * denProd fs := by
  simpa using (efActual_scale events fs prev pr k (fun _ => 1)).trans
    (congrArg (k * ·) (efActual_one events fs prev pr))

theorem efActual_append (events : FibreEvents) (fs gs prev : List Factor) (pr : List Nat)
    (g : List Nat → Nat) : efActual events (fs ++ gs) prev pr g =
    efActual events fs prev pr (fun xs =>
      efActual events gs (prev ++ fs) (xs.reverse ++ pr) (fun ys => g (xs ++ ys))) := by
  induction fs generalizing prev pr g with
  | nil => simp [efActual]
  | cons f fs ih =>
    simp only [List.cons_append, efActual]
    congr 1
    funext v
    simpa [List.reverse_cons, List.append_assoc] using ih (prev ++ [f]) (v :: pr) (fun xs => g (v :: xs))

def coveredAlong (events : FibreEvents) : List Factor → List Factor → List Nat → List Nat → Bool
  | f :: fs, prev, pr, v :: vs => events prev f pr v || coveredAlong events fs (prev ++ [f]) (v :: pr) vs
  | _, _, _, _ => false

theorem coveredAlong_append (events : FibreEvents) (fs gs prev : List Factor) (pr : List Nat)
    {xs : List Nat} (hx : xs ∈ tuples fs) (ys : List Nat) :
    coveredAlong events (fs ++ gs) prev pr (xs ++ ys) =
    (coveredAlong events fs prev pr xs || coveredAlong events gs (prev ++ fs) (xs.reverse ++ pr) ys) := by
  induction fs generalizing xs prev pr with
  | nil => have hs : xs = [] := mem_tuples.mp hx; subst xs; simp [coveredAlong]
  | cons f fs ih =>
    obtain ⟨v, vs, rfl, _, hv⟩ := mem_tuples.mp hx
    simp only [List.cons_append, coveredAlong]
    rw [ih (prev ++ [f]) (v :: pr) (mem_tuples.mpr hv)]
    simp [List.append_assoc, List.reverse_cons, Bool.or_assoc]

/-- On adding a layer, the previous union mass is multiplied by the new
factor denominator; the fresh contribution is at most its covered mass. -/
theorem coveredAlong_snoc (events : FibreEvents) (fs : List Factor) (f : Factor) :
    efActual events (fs ++ [f]) [] [] (fun xs => if coveredAlong events (fs ++ [f]) [] [] xs then 1 else 0) ≤
    tail f 0 * efActual events fs [] [] (fun xs => if coveredAlong events fs [] [] xs then 1 else 0) +
    efActual events fs [] [] (fun xs =>
      100 * (List.range (base f)).countP (events fs f xs.reverse) - delta f.1 * base f) := by
  rw [efActual_append, ← efActual_scale, ← efActual_add]
  apply efActual_mono
  intro xs hx
  simp only [List.nil_append, List.append_nil, efActual]
  have hfun : (fun v => if coveredAlong events (fs ++ [f]) [] [] (xs ++ [v]) then 1 else 0) =
      (fun v => if coveredAlong events fs [] [] xs || events fs f xs.reverse v then 1 else 0) := by
    funext v
    rw [coveredAlong_append events fs [f] [] [] hx [v]]
    simp [coveredAlong]
  rw [hfun]
  cases hc : coveredAlong events fs [] [] xs with
  | false =>
    simpa using Nat.le_of_eq (fibreWeight_covered (events fs f xs.reverse) (base f) (delta f.1)
      (Nat.le_trans (delta_le _) (by decide)))
  | true =>
    simp only [Bool.true_or, ↓reduceIte, Nat.mul_one]
    rw [fibreWeight_total]
    exact Nat.le_add_right _ _

#print axioms coveredAlong_snoc

end Erdos273
