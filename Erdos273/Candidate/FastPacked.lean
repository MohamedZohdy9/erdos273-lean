import Erdos273.Candidate.Quick

namespace Erdos273.Candidate
open Erdos273

private def geom (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + b * geom b n

private theorem geom_mul (b n : Nat) (hb : 1 ≤ b) :
    geom b n * (b-1) = b^n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ih, Nat.mul_sub, Nat.mul_one,
      ← Nat.pow_succ']
    change b-1+(b^(n+1)-b) = b^(n+1)-1
    have h := Nat.one_le_pow n b hb
    have h' := Nat.mul_le_mul_left b h
    rw [Nat.mul_one, ← Nat.pow_succ'] at h'
    change b ≤ b^(n+1) at h'
    omega

private theorem geom_div (b n : Nat) (hb : 1 < b) :
    (b^n - 1) / (b-1) = geom b n := by
  rw [← geom_mul b n (by omega), Nat.mul_div_cancel _ (by omega : 0 < b-1)]

private def pulseCount (q n : Nat) : Nat := (n+q-1)/q

private theorem pulse_step (q n : Nat) (hq : 0 < q) (hn : 0 < n) :
    pulseCount q n = pulseCount q (n-q) + 1 := by
  by_cases h : q ≤ n
  · unfold pulseCount
    rw [show n+q-1 = (n-q+q-1)+q by omega, Nat.add_div_right _ hq]
  · unfold pulseCount
    rw [show n-q = 0 by omega, Nat.zero_add, Nat.div_eq_of_lt (by omega : q-1 < q)]
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hq).mpr (by omega)

private theorem stripes_geom (q fuel len : Nat) (hq : 0 < q) (hl : len ≤ fuel) :
    stripes q fuel len = geom (radix^q) (pulseCount q len) := by
  induction fuel generalizing len with
  | zero =>
    have : len = 0 := by omega
    subst len
    simp [stripes, pulseCount, Nat.div_eq_of_lt (by omega : q-1 < q), geom]
  | succ fuel ih =>
    by_cases h : len = 0
    · subst len
      simp [stripes, pulseCount, Nat.div_eq_of_lt (by omega : q-1 < q), geom]
    · rw [stripes, if_neg h, pulse_step q len hq (by omega), geom, ih (len-q) (by omega)]
      rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm]
      rfl

/-- One exact geometric sum per stride, rather than one bignum per multiple. -/
def fastStripe (lo len q : Nat) : Nat :=
  let r := first lo q
  if r < len then
    let b := radix^q
    (((b ^ pulseCount q (len-r))-1)/(b-1)) <<< (32*r)
  else 0

theorem fastStripe_eq (lo len q : Nat) (hq : 0 < q) : fastStripe lo len q = stripe lo len q := by
  simp only [fastStripe, stripe]
  by_cases hh : first lo q < len
  · rw [if_pos hh, if_pos hh, geom_div _ _ (Nat.one_lt_pow (by omega : q ≠ 0) (by decide : 1 < radix)),
      ← stripes_geom q (len-first lo q) (len-first lo q) hq (Nat.le_refl _)]
  · simp [hh]

def fastPacked (qs : List Nat) (lo len : Nat) : Nat :=
  (qs.map fun q => coefficient q * fastStripe lo len q).sum

theorem fastPacked_eq (qs : List Nat) (lo len : Nat) (h : ∀ q ∈ qs, 0 < q) :
    fastPacked qs lo len = packed qs lo len := by
  unfold fastPacked packed
  rw [List.map_congr_left]
  intro q hq
  rw [fastStripe_eq _ _ _ (h q hq)]

private theorem encode_lt_pow (n : Nat) (g : Nat → Nat) (hg : ∀ i, g i < radix) :
    encode n g < radix^n := by
  induction n generalizing g with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i => g (i+1)) (fun i => hg _)
    have h' : radix * (encode n (fun i => g (i+1)) + 1) ≤ radix * radix^n :=
      Nat.mul_le_mul_left _ h
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_succ'] at h'
    rw [encode]
    have h0 := hg 0
    change g 0 + radix * encode n (fun i => g (i+1)) < radix^n.succ
    omega

/-- Small leaf scans; the tree splits the packed number before repeated shifts. -/
def scanLeaf (cut : Nat) (keys : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | len+1, lo, v =>
    (decide (v % radix < cut) || keys.contains lo) && scanLeaf cut keys len (lo+1) (v/radix)

private theorem scanLeaf_sound (cut : Nat) (keys : List Nat) (len lo : Nat) (g : Nat → Nat)
    (hb : ∀ i, g i < radix) (hscan : scanLeaf cut keys len lo (encode len g) = true) :
    ∀ i < len, cut ≤ g i → lo+i ∈ keys := by
  induction len generalizing lo g with
  | zero => intro i hi; omega
  | succ len ih =>
    rw [scanLeaf, encode] at hscan
    have hmod : (g 0 + radix * encode len (fun i => g (i+1))) % radix = g 0 := by
      rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hb 0)]
    have hdiv : (g 0 + radix * encode len (fun i => g (i+1))) / radix = encode len (fun i => g (i+1)) := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hb 0), Nat.zero_add]
    rw [hmod, hdiv] at hscan
    obtain ⟨hf,ht⟩ := Bool.and_eq_true_iff.mp hscan
    intro i hi hv
    cases i with
    | zero =>
      have hfalse : decide (g 0 < cut) = false := decide_eq_false (by omega)
      rw [hfalse, Bool.false_or] at hf
      simpa using hf
    | succ i =>
      have hh := ih (lo+1) (fun i => g (i+1)) (fun i => hb _) ht i (by omega) hv
      simpa [Nat.add_assoc, Nat.add_comm i 1] using hh

def scanTree (cut : Nat) (keys : List Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, len, lo, v => scanLeaf cut keys len lo v
  | fuel+1, len, lo, v =>
    if len ≤ 32 then scanLeaf cut keys len lo v else
      let n := len/2
      let m := radix^n
      scanTree cut keys fuel n lo (v%m) && scanTree cut keys fuel (len-n) (lo+n) (v/m)

private theorem scanTree_sound (cut : Nat) (keys : List Nat) (fuel len lo : Nat) (g : Nat → Nat)
    (hb : ∀ i, g i < radix) (hscan : scanTree cut keys fuel len lo (encode len g) = true) :
    ∀ i < len, cut ≤ g i → lo+i ∈ keys := by
  induction fuel generalizing len lo g with
  | zero => exact scanLeaf_sound cut keys len lo g hb hscan
  | succ fuel ih =>
    rw [scanTree] at hscan
    split at hscan
    · exact scanLeaf_sound cut keys len lo g hb hscan
    · let n := len/2
      have hn : n + (len-n) = len := by dsimp [n]; omega
      have he := encode_append n (len-n) g
      rw [hn] at he
      change (scanTree cut keys fuel n lo (encode len g % radix^n) &&
        scanTree cut keys fuel (len-n) (lo+n) (encode len g / radix^n)) = true at hscan
      have hn' := encode_lt_pow n g hb
      have hr : 0 < radix^n := Nat.pow_pos (by decide)
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn', Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt hn', Nat.zero_add] at hscan
      obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp hscan
      intro i hi hc
      by_cases hl' : i < n
      · exact ih n lo g hb hl i hl' hc
      · have he : n+(i-n) = i := by omega
        have hh' := ih (len-n) (lo+n) (fun j => g (n+j)) (fun j => hb _) hh (i-n) (by omega) (by simpa [he] using hc)
        simpa [Nat.add_assoc, he] using hh'

def fastCheckBlock (cut : Nat) (qs keys : List Nat) (lo len : Nat) : Bool :=
  scanTree cut keys 16 len lo (fastPacked qs lo len)

theorem fastBlock_sound (cap slack : Nat) (qs keys : List Nat) (hqs : qs = smallQsAt cap)
    (hc : scale*(cap+1) < radix) (lo len : Nat)
    (h : fastCheckBlock (2*scale-slack) qs keys lo len = true) {M : Nat} (hlo : lo ≤ M) (hhi : M < lo+len)
    (hm : 2*scale-slack ≤ smallWeightAt cap M) : M ∈ keys := by
  subst qs
  have hpos : ∀ q ∈ smallQsAt cap, 0 < q := by
    intro q hq
    have h2 : 2 ≤ q := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hq).2).1
    omega
  unfold fastCheckBlock at h
  rw [fastPacked_eq _ _ _ hpos, packed_eq _ _ _ hpos] at h
  have he := scanTree_sound _ keys 16 len lo (fun i => smallWeightAt cap (lo+i))
    (fun _ => smallWeightAt_lt_radix cap _ hc) h (M-lo) (by omega)
  simp only [Nat.add_sub_of_le hlo] at he
  exact he hm

/-- No global search cap. Both half-open endpoints and every surviving
key are part of the checked premise. -/
def CompleteOn (keys : List Nat) (lo hi : Nat) : Prop :=
  ∀ M, lo ≤ M → M < hi → 0 < M → 2*M ≤ poolSum (2*M) → 2*M ∈ keys

theorem fastQuick_sound (cap slack : Nat) (qs keys : List Nat) (hqs : qs = smallQsAt cap)
    (hc : scale*(cap+1) < radix) (lo len : Nat) (xs : List Mark)
    (hk : scale * ((lo+len-1)/(cap+1)+1) ≤ 2*(cap+1)*slack)
    (hs : fastCheckBlock (2*scale-slack) qs (xs.map Prod.fst) lo len = true)
    (hq : xs.all (quickMarkOk keys) = true) : CompleteOn keys lo (lo+len) := by
  intro M hlo hhi hp hb
  obtain ⟨x,hx,he⟩ := List.mem_map.mp
    (fastBlock_sound cap slack qs _ hqs hc lo len hs hlo hhi (prefilter_at hp hhi hk hb))
  rw [← he] at hp hb ⊢
  exact quickMark_sound keys x hp ((List.all_eq_true.mp hq) x hx) hb

#print axioms fastStripe_eq
#print axioms fastQuick_sound

end Erdos273.Candidate
