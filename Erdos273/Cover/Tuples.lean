import Erdos273.Scalar

/-!
Erdos273.Cover.Tuples: the CRT coordinate product space.

For a factor list `fs = [(p₀,e₀), …]` the covering and measure arguments live
on tuples `t : List Nat` with coordinate `h` below `p_h^e_h`. This file gives
the enumeration, its length and nodup facts, and the finite pigeonhole step
used to transport non-covering from tuples back to `range L`.
-/

namespace Erdos273

/-- Product of the prime powers of a factor list. -/
def fprod : List Factor → Nat
  | [] => 1
  | f :: fs => f.1 ^ f.2 * fprod fs

/-- All coordinate tuples over the factor list, coordinate 0 at the head. -/
def tuples : List Factor → List (List Nat)
  | [] => [[]]
  | f :: fs => (List.range (f.1 ^ f.2)).flatMap fun v =>
      (tuples fs).map fun t => v :: t

/-- A tuple is valid: right length, every coordinate in range. -/
def validTuple : List Factor → List Nat → Prop
  | [], t => t = []
  | f :: fs, t => ∃ v t', t = v :: t' ∧ v < f.1 ^ f.2 ∧ validTuple fs t'

theorem mem_tuples {fs : List Factor} {t : List Nat} :
    t ∈ tuples fs ↔ validTuple fs t := by
  induction fs generalizing t with
  | nil =>
    simp [tuples, validTuple]
  | cons f fs ih =>
    cases t with
    | nil =>
      constructor
      · intro h
        rw [tuples, List.mem_flatMap] at h
        obtain ⟨v, -, hvm⟩ := h
        rw [List.mem_map] at hvm
        obtain ⟨s, -, hcon⟩ := hvm
        exact absurd hcon (List.cons_ne_nil _ _)
      · intro h
        obtain ⟨v, t', hcon, -, -⟩ := h
        exact absurd hcon.symm (List.cons_ne_nil _ _)
    | cons v t' =>
      constructor
      · intro h
        rw [tuples, List.mem_flatMap] at h
        obtain ⟨w, hw, hwm⟩ := h
        rw [List.mem_map] at hwm
        obtain ⟨s, hs, hcon⟩ := hwm
        rw [List.mem_range] at hw
        exact ⟨w, s, hcon.symm, hw, ih.mp hs⟩
      · intro h
        obtain ⟨w, s, heq, hw, hs⟩ := h
        have hmem : w :: s ∈ tuples (f :: fs) := by
          rw [tuples, List.mem_flatMap]
          exact ⟨w, List.mem_range.mpr hw, List.mem_map_of_mem (ih.mpr hs)⟩
        exact heq.symm ▸ hmem

theorem List.sum_map_const {α : Type} (l : List α) (n : Nat) :
    (l.map fun _ => n).sum = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem tuples_length (fs : List Factor) : (tuples fs).length = fprod fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [tuples, List.length_flatMap]
    have hf : (fun v => ((tuples fs).map fun t => v :: t).length)
        = (fun _ => (tuples fs).length) := by
      funext v
      rw [List.length_map]
    rw [hf, List.sum_map_const, List.length_range, ih, fprod]
    exact Nat.mul_comm _ _

theorem tuples_nodup (fs : List Factor) : (tuples fs).Nodup := by
  induction fs with
  | nil => simp [tuples]
  | cons f fs ih =>
    rw [tuples, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro v _
      rw [List.pairwise_map]
      exact ih.imp fun h hcon => by
        injection hcon with _ htail
        exact h htail
    · exact List.nodup_range.imp fun hne x hx y hy => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
        intro hcon
        injection hcon with hhead _
        exact hne hhead

/-- Finite pigeonhole: a nodup list whose elements all lie in a finite list
has length at most that list's length. -/
theorem nodup_length_le {α : Type} [BEq α] [LawfulBEq α] {u xs : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ u) : xs.length ≤ u.length := by
  induction xs generalizing u with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons]
    have hxu : x ∈ u := hsub x List.mem_cons_self
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hsub' : ∀ y ∈ xs, y ∈ u.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnot (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hle := ih hnd' hsub'
    rw [List.length_erase_of_mem hxu] at hle
    have hpos : 0 < u.length := List.length_pos_of_mem hxu
    omega

#print axioms tuples_length
#print axioms tuples_nodup
#print axioms nodup_length_le

end Erdos273
