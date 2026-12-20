import Erdos273.Scalar

namespace Erdos273

theorem tail_den_pos (f : Factor) (hp : 2 ≤ f.1) : 0 < tail f 0 := by
  have hd := delta_le f.1
  simp only [tail, ↓reduceIte, base]
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

/-- Adjacent tails are nonincreasing, including the first step for the prime 2. -/
theorem tail_step (f : Factor) (hp : 2 ≤ f.1) (j : Nat) : tail f (j + 1) ≤ tail f j := by
  cases j with
  | zero => exact tail_one_le_zero f hp
  | succ j =>
    by_cases hj : j.succ + 1 ≤ f.2
    · have hk : j.succ ≤ f.2 := by omega
      have hexp : f.2 - j.succ = (f.2 - (j.succ + 1)).succ := by omega
      simp only [tail, Nat.succ_ne_zero, if_pos hj, if_pos hk]
      rw [hexp, Nat.pow_succ]
      exact Nat.mul_le_mul_left 100 (by
        simpa using Nat.mul_le_mul_left (f.1 ^ (f.2 - (j.succ + 1))) (show 1 ≤ f.1 by omega))
    · have hz : tail f (j.succ + 1) = 0 := by
        simp [tail, hj]
      rw [hz]
      exact Nat.zero_le _

/-- Telescoping identity with natural subtraction, justified by `tail_step`. -/
theorem tail_telescopes (f : Factor) (hp : 2 ≤ f.1) (n : Nat) :
    (((List.range n).map fun j => tail f j - tail f (j + 1)).sum + tail f n) = tail f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, sum_map_append]
    simp only [List.map_singleton, List.sum_cons, List.sum_nil]
    have hle := tail_step f hp n
    omega

/-- The finite numerator masses sum to their common positive denominator. -/
theorem tail_mass_total (f : Factor) (hp : 2 ≤ f.1) :
    ((List.range (f.2 + 1)).map fun j => tail f j - tail f (j + 1)).sum = tail f 0 := by
  have h := tail_telescopes f hp (f.2 + 1)
  have hz : tail f (f.2 + 1) = 0 := by
    simp [tail]
  simpa [hz] using h

#print axioms tail_den_pos
#print axioms tail_step
#print axioms tail_mass_total

end Erdos273
