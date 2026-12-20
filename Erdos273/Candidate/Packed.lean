import Erdos273.Candidate.Bounds

namespace Erdos273.Candidate

/-- Lanes in an arbitrary-precision natural: no machine-integer overflow. -/
def radix : Nat := 4294967296

def encode : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, g => g 0 + radix * encode n (fun i => g (i+1))

theorem encode_congr {n : Nat} {g h : Nat → Nat} (he : ∀ i < n, g i = h i) :
    encode n g = encode n h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    rw [encode, encode, he 0 (by omega), ih (fun i hi => he (i+1) (by omega))]

theorem encode_zero (n : Nat) : encode n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encode, ih]

theorem encode_add (n : Nat) (g h : Nat → Nat) :
    encode n (fun i => g i + h i) = encode n g + encode n h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    simp only [encode, ih, Nat.mul_add]
    omega

theorem encode_scale (n k : Nat) (g : Nat → Nat) :
    encode n (fun i => k * g i) = k * encode n g := by
  induction n generalizing g with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode, ih, Nat.mul_add]
    ac_rfl

theorem encode_append (n m : Nat) (g : Nat → Nat) :
    encode (n+m) g = encode n g + radix^n * encode m (fun i => g (n+i)) := by
  induction n generalizing g with
  | zero => simp [encode]
  | succ n ih =>
    have he : (fun i => g (n + i + 1)) = (fun i => g (n + 1 + i)) := by
      funext i; congr 1; omega
    rw [show n+1+m = (n+m)+1 by omega]
    simp only [encode, ih, he, Nat.mul_add]
    rw [Nat.pow_succ, Nat.mul_comm _ radix, Nat.mul_assoc, Nat.add_assoc]

private theorem shift_lane (a n : Nat) : a <<< (32*n) = radix^n * a := by
  rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm]
  rfl

/-- A unit digit at each offset divisible by `q`, cut off at `len`.
The recursion jumps by `q`, rather than visiting all the lanes. -/
def stripes (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, len => if len = 0 then 0 else 1 + (stripes q fuel (len-q) <<< (32*q))

private theorem encode_ones_first (q len : Nat) (hl : len ≤ q) (hp : 0 < len) :
    encode len (fun i => if q ∣ i then 1 else 0) = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0)
  rw [encode, if_pos (Nat.dvd_zero _)]
  have hz : encode k (fun i => if q ∣ i+1 then 1 else 0) = 0 := by
    refine (encode_congr (h := fun _ => 0) ?_).trans (encode_zero k)
    intro i hi
    rw [if_neg]
    intro hd
    have hle := Nat.le_of_dvd (by omega : 0 < i+1) hd
    omega
  rw [hz, Nat.mul_zero, Nat.add_zero]

theorem stripes_eq (q fuel len : Nat) (hq : 0 < q) (hl : len ≤ fuel) :
    stripes q fuel len = encode len (fun i => if q ∣ i then 1 else 0) := by
  induction fuel generalizing len with
  | zero =>
    have he : len = 0 := by omega
    subst len
    rfl
  | succ fuel ih =>
    rw [stripes]
    split
    · next h => subst len; rfl
    · next hp =>
      rw [shift_lane, ih (len-q) (by omega)]
      by_cases hle : len ≤ q
      · rw [encode_ones_first q len hle (by omega), Nat.sub_eq_zero_of_le hle, encode]; simp
      · have h : q+(len-q) = len := by omega
        have henc := encode_append q (len-q) (fun i => if q ∣ i then 1 else 0)
        rw [h] at henc
        rw [henc]
        rw [encode_ones_first q q (Nat.le_refl _) hq]
        have he : (fun i => if q ∣ q+i then 1 else 0) = (fun i => if q ∣ i then 1 else 0) := by
          funext i
          have hh := Nat.dvd_sub_iff_left (n := q+i) (Nat.le_add_right q i) (Nat.dvd_refl q)
          have hi : q+i-q = i := by omega
          rw [hi] at hh
          simp [hh]
        rw [he]

/-- First nonnegative offset from `lo` where a multiple of `q` occurs. -/
def first (lo q : Nat) : Nat := if lo%q = 0 then 0 else q-lo%q

theorem first_lt (lo q : Nat) (hq : 0 < q) : first lo q < q := by
  unfold first
  split <;> omega

theorem first_dvd (lo q : Nat) (hq : 0 < q) : q ∣ lo + first lo q := by
  unfold first
  split
  · next h => rw [Nat.add_zero]; exact Nat.dvd_of_mod_eq_zero h
  · next h =>
    have hh := Nat.mod_add_div lo q
    have hlt := Nat.mod_lt lo hq
    refine ⟨lo/q+1, ?_⟩
    rw [Nat.mul_succ]; omega

private theorem first_no_dvd (lo q i : Nat) (hq : 0 < q) (hi : i < first lo q) : ¬ q ∣ lo+i := by
  intro hd
  have hmod := Nat.mod_add_div lo q
  have hr := Nat.mod_lt lo hq
  have hlt : i < q := Nat.lt_trans hi (first_lt lo q hq)
  have hm : 0 < lo%q+i ∧ lo%q+i < q := by
    unfold first at hi
    split at hi <;> omega
  have he : (lo+i)%q = lo%q+i := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm.2]
  rw [Nat.mod_eq_zero_of_dvd hd] at he
  omega

def stripe (lo len q : Nat) : Nat :=
  let r := first lo q
  if r < len then stripes q (len-r) (len-r) <<< (32*r) else 0

theorem stripe_eq (lo len q : Nat) (hq : 0 < q) :
    stripe lo len q = encode len (fun i => if q ∣ lo+i then 1 else 0) := by
  unfold stripe
  let r := first lo q
  change (if r < len then stripes q (len-r) (len-r) <<< (32*r) else 0) = _
  split
  · next h =>
    rw [shift_lane, stripes_eq _ _ _ hq (Nat.le_refl _)]
    have hlen : r+(len-r) = len := by omega
    have henc := encode_append r (len-r) (fun i => if q ∣ lo+i then 1 else 0)
    rw [hlen] at henc
    rw [henc]
    have hz : encode r (fun i => if q ∣ lo + i then 1 else 0) = 0 := by
      exact (encode_congr (h := fun _ => 0) (fun i hi => if_neg (first_no_dvd lo q i hq hi))).trans (encode_zero r)
    rw [hz, Nat.zero_add]
    congr 1
    apply encode_congr
    intro i _
    have hh := Nat.dvd_sub_iff_left (n := lo+(r+i)) (k := lo+r) (by omega) (first_dvd lo q hq)
    rw [show lo+(r+i)-(lo+r) = i by omega] at hh
    simp [hh]
  · next h =>
    symm
    exact (encode_congr (h := fun _ => 0)
      (fun i hi => if_neg (first_no_dvd lo q i hq (by omega)))).trans (encode_zero len)

/-- Pack the weighted sieve of a block. Separating the list of strides allows
it to be computed once and certified against `smallQs`. -/
def packed (qs : List Nat) (lo len : Nat) : Nat :=
  (qs.map fun q => coefficient q * stripe lo len q).sum

theorem packed_eq (qs : List Nat) (lo len : Nat) (hq : ∀ q ∈ qs, 0 < q) :
    packed qs lo len = encode len (fun i => (qs.map fun q => if q ∣ lo+i then coefficient q else 0).sum) := by
  induction qs with
  | nil => simp [packed, encode_zero]
  | cons q qs ih =>
    simp only [packed, List.map_cons, List.sum_cons]
    rw [stripe_eq _ _ _ (hq q List.mem_cons_self), ← encode_scale]
    have ht : (qs.map fun q => coefficient q * stripe lo len q).sum =
        encode len (fun i => (qs.map fun q => if q ∣ lo+i then coefficient q else 0).sum) :=
      ih (fun p hp => hq p (List.mem_cons_of_mem _ hp))
    -- Combine the two encoded contributions once the tail is normalized.
    rw [ht, ← encode_add]
    apply encode_congr
    intro i _
    by_cases h : q ∣ lo+i <;> simp [h]


private theorem coefficient_le (q : Nat) : coefficient q ≤ scale := by
  by_cases hq : q = 0
  · simp [hq, coefficient]
  · have hp : 0 < q := by omega
    have hs := Nat.le_mul_of_pos_left scale hp
    have h : (scale + q - 1) / q < scale+1 := (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm scale q]
      omega)
    exact Nat.le_of_lt_succ h

private theorem sum_le_len {α : Type} (xs : List α) (g : α → Nat) (k : Nat) (h : ∀ x ∈ xs, g x ≤ k) :
    (xs.map g).sum ≤ k * xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    rw [Nat.add_comm (k * xs.length)]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem smallWeightAt_lt_radix (c M : Nat) (hc : scale * (c+1) < radix) : smallWeightAt c M < radix := by
  have hn : (smallQsAt c).length ≤ c+1 := by simpa [smallQsAt] using List.length_filter_le qOk (List.range (c+1))
  refine Nat.lt_of_le_of_lt (Nat.le_trans (sum_le_len _ _ scale ?_) (Nat.mul_le_mul_left _ hn)) hc
  intro q _
  by_cases h : q ∣ M
  · exact if_pos h ▸ coefficient_le q
  · rw [if_neg h]; exact Nat.zero_le _

theorem smallWeight_lt_radix (M : Nat) : smallWeight M < radix :=
  smallWeightAt_lt_radix cap M (by decide)

/-- Check that all high lanes in a block are accounted for by marked keys. -/
def scan (keys : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | len+1, lo, v =>
    (decide (v % radix < cutoff) || keys.contains lo) && scan keys len (lo+1) (v/radix)

private theorem scan_sound (keys : List Nat) (len lo : Nat) (g : Nat → Nat)
    (hb : ∀ i, g i < radix) (hscan : scan keys len lo (encode len g) = true) :
    ∀ i < len, cutoff ≤ g i → lo+i ∈ keys := by
  induction len generalizing lo g with
  | zero => intro i hi; omega
  | succ len ih =>
    rw [scan, encode] at hscan
    have hlo := hb 0
    have hmod : (g 0 + radix * encode len (fun i => g (i+1))) % radix = g 0 := by
      rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlo]
    have hdiv : (g 0 + radix * encode len (fun i => g (i+1))) / radix = encode len (fun i => g (i+1)) := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hmod, hdiv] at hscan
    obtain ⟨hf,ht⟩ := Bool.and_eq_true_iff.mp hscan
    intro i hi hv
    cases i with
    | zero =>
      have hfalse : decide (g 0 < cutoff) = false := decide_eq_false (by omega)
      rw [hfalse, Bool.false_or] at hf
      simpa using hf
    | succ i =>
      have hh := ih (lo+1) (fun i => g (i+1)) (fun i => hb _) ht i (by omega) hv
      simpa [Nat.add_assoc, Nat.add_comm i 1] using hh

def checkBlock (qs keys : List Nat) (lo len : Nat) : Bool := scan keys len lo (packed qs lo len)

theorem block_sound (qs keys : List Nat) (hqs : qs = smallQs) (lo len : Nat)
    (h : checkBlock qs keys lo len = true) {M : Nat} (hlo : lo ≤ M) (hhi : M < lo+len)
    (hm : cutoff ≤ smallWeight M) : M ∈ keys := by
  subst qs
  have hpos : ∀ q ∈ smallQs, 0 < q := by
    intro q hq
    have h2 : 2 ≤ q := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hq).2).1
    omega
  unfold checkBlock at h
  rw [packed_eq _ _ _ hpos] at h
  have he := scan_sound keys len lo (fun i => smallWeight (lo+i)) (fun _ => smallWeight_lt_radix _) h (M-lo) (by omega)
  simp only [Nat.add_sub_of_le hlo] at he
  exact he hm

#print axioms block_sound

end Erdos273.Candidate
