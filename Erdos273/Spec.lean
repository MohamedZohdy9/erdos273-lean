import CertKit.RowTree

/-!
Erdos273.Spec: the filter and the union-bound scalar for the Erdős #273
divisor pool, as a Lean 4 specification over plain `Nat`.

Problem shape: a covering system whose distinct moduli all have the form
`p - 1` with `p ≥ 5` prime would have a period `L` (the lcm of its moduli).
Every allowed modulus divides `L`, so the candidate pool for `L` is

  `pool(L) = {m : m ∣ L, 4 ≤ m, m + 1 prime}`.

A cover of `ZMod L` (equivalently of `ℤ`, since every modulus divides `L`) by
one residue class per modulus needs at least `L` slots, while a class mod `m`
covers exactly `L / m` slots. Hence a cover implies `poolSum L ≥ L`, where

  `poolSum L = ∑_{m ∈ pool(L)} L / m`.

This file defines the Bool/Prop filter and proves the two structural facts
the C producer (`candidate_sieve.cpp`, `scalar.cpp`) relies on:

1. `poolSum_odd`: odd periods have an empty pool (no allowed modulus can be
   odd, since `m + 1` would be an even prime `> 2`).
2. `poolSum_two_mul`: for `L = 2 * M` the pool is exactly
   `{2 q : q ∣ M, 2 ≤ q, 2 q + 1 prime}` and
   `poolSum (2 M) = ∑_{q ∣ M, 2 ≤ q, 2 q + 1 prime} M / q`,
   which is the `T = ∑ n / q` the sieve accumulates: soundness of the filter.

The covering union bound is proved in `Erdos273.FilterSound`.
-/

namespace Erdos273

/-- Boolean primality: trial division over `List.range n`. -/
def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun k => decide (k < 2) || (n % k != 0)

/-- Mathematical primality, the proposition `isPrime` certifies. -/
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ k, 2 ≤ k → k < n → ¬ k ∣ n

/-- Reflection bridge: the Bool checker decides the Prop. -/
theorem isPrime_iff (n : Nat) : isPrime n = true ↔ Prime n := by
  constructor
  · intro h
    obtain ⟨h2, hall⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨decide_eq_true_iff.mp h2, fun k hk2 hkn hdiv => ?_⟩
    have hk : (decide (k < 2) || (n % k != 0)) = true :=
      (List.all_eq_true.mp hall) k (List.mem_range.mpr hkn)
    have hlt : decide (k < 2) = false := decide_eq_false_iff_not.mpr (by omega)
    rw [hlt, Bool.false_or, bne_iff_ne] at hk
    rcases hdiv with ⟨c, rfl⟩
    exact hk (Nat.mul_mod_right _ _)
  · rintro ⟨h2, hnd⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true_iff.mpr h2, List.all_eq_true.mpr fun k hk => ?_⟩
    rw [List.mem_range] at hk
    by_cases hk2 : k < 2
    · rw [decide_eq_true_iff.mpr hk2]; exact Bool.true_or _
    · have hne : n % k ≠ 0 := fun hz => hnd k (by omega) hk (Nat.dvd_of_mod_eq_zero hz)
      rw [decide_eq_false_iff_not.mpr hk2, Bool.false_or, bne_iff_ne]
      exact hne

instance : DecidablePred Prime := fun n =>
  decidable_of_iff (isPrime n = true) (isPrime_iff n)

/-- An even number `≥ 4` is never prime. -/
theorem not_prime_of_even {n : Nat} (h4 : 4 ≤ n) (he : n % 2 = 0) : ¬ Prime n := by
  rintro ⟨h2, hnd⟩
  exact hnd 2 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)

/-- The eligible-modulus filter: `m` may appear in a covering of the required
shape. `m = p - 1` with `p ≥ 5` prime iff `4 ≤ m` and `m + 1` is prime. -/
def eligible (m : Nat) : Prop := 4 ≤ m ∧ Prime (m + 1)

/-- Boolean filter used by producers and tables. -/
def eligB (m : Nat) : Bool := decide (4 ≤ m) && isPrime (m + 1)

/-- Reflection bridge for the filter. -/
theorem eligB_iff (m : Nat) : eligB m = true ↔ eligible m := by
  unfold eligB eligible
  rw [Bool.and_eq_true, decide_eq_true_iff, isPrime_iff]

instance : DecidablePred eligible := fun m =>
  decidable_of_iff (eligB m = true) (eligB_iff m)

/-- An odd `m` is never eligible: `m + 1` would be an even prime `≥ 4`. -/
theorem eligible_odd_false (q : Nat) : eligB (2 * q + 1) = false := by
  by_cases hq : q = 0
  · subst hq; rfl
  · have h4 : 4 ≤ (2 * q + 1) + 1 := by omega
    have he : ((2 * q + 1) + 1) % 2 = 0 := by
      have h : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
      rw [h]
      exact Nat.mul_mod_right _ _
    have hnp := not_prime_of_even h4 he
    rw [eligB, Bool.and_eq_false_iff]
    right
    cases hb : isPrime (2 * q + 1 + 1) with
    | false => rfl
    | true => exact absurd ((isPrime_iff _).mp hb) hnp

/-- Every eligible modulus is even. -/
theorem eligible_even {m : Nat} (h : eligible m) : m % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · exact h0
  · exfalso
    obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    have hb := (eligB_iff (2 * q + 1)).mpr h
    rw [eligible_odd_false] at hb
    exact Bool.noConfusion hb

/-- The pool of a period, as a sum of class sizes over `range (L + 1)`:
`∑ L / m` over eligible divisors `m` of `L`. When `m ∣ L`, `L / m` is the
number of points of `ZMod L` in any one residue class mod `m`. -/
def poolSum (L : Nat) : Nat :=
  ((List.range (L + 1)).filter fun m => eligB m && decide (m ∣ L)).map (L / ·) |>.sum

/-- Odd periods have an empty pool: no even `m` divides an odd `L`. This is
the "odd periods cannot contain an allowed even modulus" step. -/
theorem poolSum_odd {L : Nat} (hL : L % 2 = 1) : poolSum L = 0 := by
  have hnil : (List.range (L + 1)).filter (fun m => eligB m && decide (m ∣ L)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro m hm hpm
    obtain ⟨hm4, hdvd⟩ := Bool.and_eq_true_iff.mp hpm
    have hme : m % 2 = 0 := eligible_even ((eligB_iff m).mp hm4)
    have hd : m ∣ L := decide_eq_true_iff.mp hdvd
    rcases hd with ⟨c, rfl⟩
    rw [Nat.mul_mod, hme] at hL
    simp at hL
  unfold poolSum
  rw [hnil]
  rfl

/-- `2 q ∣ 2 M` iff `q ∣ M`. -/
theorem dvd_two_mul_iff {q M : Nat} : (2 * q ∣ 2 * M) ↔ q ∣ M := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, Nat.mul_left_cancel (by omega : 0 < 2) ?_⟩
    calc 2 * M = 2 * q * c := hc
      _ = 2 * (q * c) := Nat.mul_assoc _ _ _
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Nat.mul_assoc]⟩

/-- Sum over an append. (Core has `List.sum_cons` but no `sum_append`.) -/
theorem sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih]; omega

/-- Sum of a mapped append. -/
theorem sum_map_append (f : Nat → Nat) (l₁ l₂ : List Nat) :
    ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
  rw [List.map_append, sum_append]

/-- Sum over a constantly-zero map. -/
theorem sum_map_zero (l : List Nat) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih]

/-- Filtering then mapping a sum is the sum of an indicator. -/
theorem filter_map_sum (p : Nat → Bool) (f : Nat → Nat) (l : List Nat) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases ha : p a = true
      · rw [List.filter_cons_of_pos ha, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, if_pos ha, ih]
      · have haf : p a = false := by
          cases hpa : p a with
          | true => exact absurd hpa ha
          | false => rfl
        have hn : ¬ (p a = true) := fun h => by rw [haf] at h; exact Bool.noConfusion h
        rw [List.filter_cons_of_neg hn, List.map_cons, List.sum_cons,
            if_neg hn, ih]
        omega

/-- Block split of a range sum: values over `range (2 n)` split into even and
odd indices. -/
theorem sum_range_two_mul (f : Nat → Nat) (n : Nat) :
    ((List.range (2 * n)).map f).sum =
    ((List.range n).map (fun i => f (2 * i))).sum +
    ((List.range n).map (fun i => f (2 * i + 1))).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2n, List.range_succ (n := 2 * n + 1), List.range_succ (n := 2 * n)]
      rw [sum_map_append, sum_map_append, List.map_singleton, List.map_singleton]
      rw [List.range_succ (n := n), sum_map_append, List.map_singleton]
      rw [sum_map_append, List.map_singleton, ih]
      simp only [List.sum_cons, List.sum_nil]
      omega

/-- Filter soundness and the scalar's `T = ∑ M / q` form: for an even period
`L = 2 M`, the pool sum equals the sum over divisors `q` of `M` with `q ≥ 2`
and `2 q + 1` prime, each contributing `M / q`. This is exactly the
accumulation in `candidate_sieve.cpp` (`T += n/q` for divisors `q` of `n`
with `2 q + 1` prime) and the budget check in `scalar.cpp`. -/
theorem poolSum_two_mul {M : Nat} (hM : 0 < M) :
    poolSum (2 * M) =
    (((List.range (M + 1)).filter
      (fun q => decide (2 ≤ q) && isPrime (2 * q + 1) && decide (q ∣ M))).map
      (M / ·)).sum := by
  unfold poolSum
  rw [filter_map_sum, filter_map_sum]
  rw [List.range_succ (n := 2 * M), List.range_succ (n := M)]
  rw [sum_map_append, sum_map_append, List.map_singleton, List.map_singleton]
  rw [sum_range_two_mul]
  -- The odd indices contribute nothing: an odd modulus is never eligible.
  have hodd : (List.range M).map
      (fun i => if (eligB (2 * i + 1) && decide (2 * i + 1 ∣ 2 * M)) then
        2 * M / (2 * i + 1) else 0)
      = (List.range M).map (fun _ => 0) := by
    rw [List.map_eq_map_iff]
    intro i hi
    rw [eligible_odd_false, Bool.false_and]
    rfl
  rw [hodd, sum_map_zero]
  -- Even indices `2 i` match the `q = i` terms of the right side, pointwise.
  have hpt : ∀ i, (if (eligB (2 * i) && decide (2 * i ∣ 2 * M)) then 2 * M / (2 * i) else 0)
      = (if (decide (2 ≤ i) && isPrime (2 * i + 1) && decide (i ∣ M)) then M / i else 0) := by
    intro i
    have hle : decide (4 ≤ 2 * i) = decide (2 ≤ i) :=
      decide_eq_decide.mpr (by omega)
    have hdvd : decide (2 * i ∣ 2 * M) = decide (i ∣ M) :=
      decide_eq_decide.mpr dvd_two_mul_iff
    have hel : eligB (2 * i) = (decide (2 ≤ i) && isPrime (2 * i + 1)) := by
      show (decide (4 ≤ 2 * i) && isPrime (2 * i + 1)) = _
      rw [hle]
    rw [hel, hdvd]
    split
    · next h =>
        obtain ⟨h2i, -⟩ := Bool.and_eq_true_iff.mp h
        have hi0 : 0 < i := by
          have hh := decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2i).1
          omega
        exact Nat.mul_div_mul_left M i (by omega : 0 < 2)
    · rfl
  have hev : (List.range M).map
      (fun i => if (eligB (2 * i) && decide (2 * i ∣ 2 * M)) then 2 * M / (2 * i) else 0)
      = (List.range M).map
      (fun i => if (decide (2 ≤ i) && isPrime (2 * i + 1) && decide (i ∣ M)) then M / i else 0) := by
    rw [List.map_eq_map_iff]
    intro i hi
    exact hpt i
  rw [hev]
  -- The boundary terms `m = 2 M` and `q = M` agree.
  have hbnd : (if (eligB (2 * M) && decide (2 * M ∣ 2 * M)) then 2 * M / (2 * M) else 0)
      = (if (decide (2 ≤ M) && isPrime (2 * M + 1) && decide (M ∣ M)) then M / M else 0) := by
    have hle : decide (4 ≤ 2 * M) = decide (2 ≤ M) :=
      decide_eq_decide.mpr (by omega)
    have hd1 : decide (2 * M ∣ 2 * M) = true := decide_eq_true_iff.mpr (Nat.dvd_refl _)
    have hd2 : decide (M ∣ M) = true := decide_eq_true_iff.mpr (Nat.dvd_refl _)
    show (if (decide (4 ≤ 2 * M) && isPrime (2 * M + 1) && decide (2 * M ∣ 2 * M)) = true
        then 2 * M / (2 * M) else 0) = _
    rw [hle, hd1, hd2, Bool.and_true,
        Nat.div_self hM, Nat.div_self (by omega : 0 < 2 * M)]
  rw [hbnd]
  omega

end Erdos273
