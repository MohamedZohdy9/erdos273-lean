import Erdos273.Spec

namespace Erdos273

def hit (m a x : Nat) : Bool := x % m == a % m

/-- The number of representatives hit in one complete period is exactly L/m. -/
theorem count_hit {m L : Nat} (hm : 0 < m) (hd : m ∣ L) (a : Nat) :
    (List.range L).countP (hit m a) = L / m := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_right k hm]
  have hblock : (List.range m).countP (hit m a) = 1 := by
    have hf : (List.range m).filter (hit m a) =
        (List.range m).filter (fun x => x == a % m) := by
      apply List.filter_congr
      intro x hx
      simp only [hit, Nat.mod_eq_of_lt (List.mem_range.mp hx)]
    rw [List.countP_eq_length_filter, hf, ← List.count_eq_length_filter,
      List.nodup_range.count, if_pos (List.mem_range.mpr (Nat.mod_lt a hm))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, List.range_add, List.countP_append, List.countP_map, ih]
    have heq : (hit m a ∘ (m * k + ·)) = hit m a := by
      funext x
      simp [hit, Nat.mul_add_mod_self_left]
    rw [heq, hblock]

private theorem count_or_le {α : Type} (p q : α → Bool) (xs : List α) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

private theorem count_any_le (ms xs : List Nat) (a : Nat → Nat) :
    xs.countP (fun x => ms.any fun m => hit m (a m) x) ≤
      (ms.map fun m => xs.countP (hit m (a m))).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (count_or_le _ _ xs) (Nat.add_le_add_left ih _)

/-- The full pool contains each eligible divisor once. Representing one class
per modulus by `a m` enforces distinctness. Any covering using a subset can
extend its residues to all pool elements, since adding classes preserves coverage. -/
def pool (L : Nat) : List Nat :=
  (List.range (L + 1)).filter fun m => eligB m && decide (m ∣ L)

theorem mem_pool_iff {m L : Nat} (hL : 0 < L) : m ∈ pool L ↔ eligible m ∧ m ∣ L := by
  simp only [pool, List.mem_filter, List.mem_range, Bool.and_eq_true, eligB_iff,
    decide_eq_true_iff]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hL h.2), h⟩⟩

/-- Finite-period covering with at most one residue for each eligible modulus
(by completing unused moduli with arbitrary residues). -/
def CoversPeriod (L : Nat) (a : Nat → Nat) : Prop :=
  ∀ x, x < L → (pool L).any (fun m => hit m (a m) x) = true

/-- Soundness of the exact density filter, independently of the CRT scalar. -/
theorem cover_implies_candidate {L : Nat} (hL : 0 < L) {a : Nat → Nat}
    (h : CoversPeriod L a) : L ≤ poolSum L := by
  let xs := List.range L
  let p := fun x => (pool L).any (fun m => hit m (a m) x)
  have hfull : xs.countP p = L := by
    rw [List.countP_eq_length_filter, List.filter_eq_self.mpr]
    · exact List.length_range
    · exact fun x hx => h x (List.mem_range.mp hx)
  have hs := count_any_le (pool L) xs a
  change xs.countP p ≤ _ at hs
  rw [hfull] at hs
  change L ≤ ((pool L).map (L / ·)).sum
  have heq : (pool L).map (fun m => xs.countP (hit m (a m))) = (pool L).map (L / ·) := by
    apply List.map_eq_map_iff.mpr
    intro m hm
    obtain ⟨hel, hd⟩ := (mem_pool_iff hL).mp hm
    exact count_hit (by have := hel.1; omega) hd (a m)
  rw [← heq]
  exact hs

#print axioms count_hit
#print axioms mem_pool_iff
#print axioms cover_implies_candidate

end Erdos273
