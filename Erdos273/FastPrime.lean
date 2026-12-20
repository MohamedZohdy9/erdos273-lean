import Erdos273.Spec

namespace Erdos273

/-- Trial division with a verified early stop at the square bound. -/
def trial (n lo : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if n < lo * lo then true else (n % lo != 0) && trial n (lo + 1) fuel

theorem trial_iff (n lo fuel : Nat) : trial n lo fuel = true ↔
    ∀ k, lo ≤ k → k < lo + fuel → k * k ≤ n → n % k ≠ 0 := by
  induction fuel generalizing lo with
  | zero =>
    simp only [trial, true_iff]
    intro k hl hu
    omega
  | succ fuel ih =>
    rw [trial]
    split
    · next hs =>
      simp only [true_iff]
      intro k hl _ hk
      have := Nat.mul_le_mul hl hl
      omega
    · next hs =>
      rw [Bool.and_eq_true, bne_iff_ne, ih]
      constructor
      · rintro ⟨hlo, hrest⟩ k hl hu hk
        by_cases he : k = lo
        · simpa [he] using hlo
        · exact hrest k (by omega) (by omega) hk
      · intro h
        exact ⟨h lo (by omega) (by omega) (by omega),
          fun k hl hu hk => h k (by omega) (by omega) hk⟩

def fastPrime (n : Nat) : Bool := decide (2 ≤ n) && trial n 2 n

theorem fastPrime_iff (n : Nat) : fastPrime n = true ↔ Prime n := by
  rw [fastPrime, Bool.and_eq_true, decide_eq_true_iff, trial_iff]
  constructor
  · rintro ⟨hn, ht⟩
    refine ⟨hn, ?_⟩
    intro k hk hn' hkdiv
    obtain ⟨c, hkc⟩ := hkdiv
    have hc : 2 ≤ c := by
      by_cases h : 2 ≤ c
      · exact h
      · have hcases : c = 0 ∨ c = 1 := by omega
        rcases hcases with rfl | rfl <;> simp_all
    by_cases h : k ≤ c
    · have hsq : k * k ≤ n := hkc ▸ Nat.mul_le_mul_left k h
      exact ht k hk (by omega) hsq ((Nat.dvd_iff_mod_eq_zero).mp ⟨c, hkc⟩)
    · have hsq : c * c ≤ n := hkc ▸ Nat.mul_le_mul_right c (by omega : c ≤ k)
      have hcn : c ≤ n := by
        have hm := Nat.mul_le_mul_right c (show 1 ≤ k by omega)
        simpa [← hkc] using hm
      exact ht c hc (by omega) hsq ((Nat.dvd_iff_mod_eq_zero).mp ⟨k, hkc.trans (Nat.mul_comm k c)⟩)
  · rintro ⟨hn, hprime⟩
    refine ⟨hn, ?_⟩
    intro k hk _ hsq hzero
    have hm : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk
    have hkn : k < n := by omega
    exact hprime k hk hkn ((Nat.dvd_iff_mod_eq_zero).mpr hzero)

def eligFast (m : Nat) : Bool := decide (4 ≤ m) && fastPrime (m + 1)

theorem eligFast_iff (m : Nat) : eligFast m = true ↔ eligible m := by
  rw [eligFast, eligible, Bool.and_eq_true, decide_eq_true_iff, fastPrime_iff]

#print axioms fastPrime_iff
#print axioms eligFast_iff

end Erdos273
