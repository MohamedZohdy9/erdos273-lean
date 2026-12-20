import Erdos273.Cover.CRT

namespace Erdos273.Candidate
open Erdos273

def cap : Nat := 1024
def scale : Nat := 1048576
def cutoff : Nat := 2 * scale - 249613
def limit : Nat := 500000

def qOk (q : Nat) : Bool := decide (2 ≤ q) && fastPrime (2*q+1)
def coefficient (q : Nat) : Nat := (scale + q - 1) / q

def smallQsAt (c : Nat) : List Nat := ((List.range (c+1)).filter qOk)

def smallQsRange (lo len : Nat) : List Nat := (List.range' lo len).filter qOk

theorem smallQsRange_join {lo n m : Nat} {xs ys : List Nat}
    (ha : xs = smallQsRange lo n) (hb : ys = smallQsRange (lo+n) m) :
    xs ++ ys = smallQsRange lo (n+m) := by
  rw [ha, hb, smallQsRange, smallQsRange, ← List.filter_append, List.range'_append_1]
  rfl

theorem smallQsRange_zero (cap : Nat) : smallQsRange 0 (cap+1) = smallQsAt cap := by
  rw [smallQsRange, smallQsAt, List.range_eq_range']


def smallQs : List Nat := smallQsAt cap

def smallWeightAt (c M : Nat) : Nat :=
  ((smallQsAt c).map fun q => if q ∣ M then coefficient q else 0).sum

def smallWeight (M : Nat) : Nat := smallWeightAt cap M

def allTerms (M : Nat) : List Nat :=
  (List.range (M+1)).filter fun q => qOk q && decide (q ∣ M)

private theorem qOk_equiv (q : Nat) : qOk q = (decide (2 ≤ q) && isPrime (2*q+1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [qOk, Bool.and_eq_true, fastPrime_iff, isPrime_iff]

theorem even_budget (M : Nat) (hm : 0 < M) : poolSum (2*M) = ((allTerms M).map (M / ·)).sum := by
  rw [poolSum_two_mul hm]
  simp [allTerms, qOk_equiv]

private theorem sum_mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem sum_mul {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    k * (xs.map f).sum = (xs.map fun x => k * f x).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [Nat.mul_add, ih]

private theorem sum_map_partition {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    (xs.map f).sum = ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem sum_le_of_nodup_subset {xs ys : List Nat} (f : Nat → Nat)
    (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨hn',hn⟩ := List.nodup_cons.mp hn
    have ha := hs a List.mem_cons_self
    have hsub : ∀ x ∈ xs, x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a by rintro rfl; exact hn' hx)).mpr (hs x (List.mem_cons_of_mem _ hx))
    have hperm : List.Perm (a :: ys.erase a) ys := (List.perm_cons_erase ha).symm
    have he := perm_sum_nat (hperm.map f)
    rw [← he]
    exact Nat.add_le_add_left (ih hn hsub) _

private theorem small_coefficient {q : Nat} (hq : 0 < q) : scale ≤ coefficient q * q := by
  have h := Nat.mod_add_div (scale + q - 1) q
  have hl := Nat.mod_lt (scale + q - 1) hq
  rw [Nat.mul_comm q] at h
  unfold coefficient
  omega

private theorem q_mem {M q : Nat} (h : q ∈ allTerms M) : q ≤ M ∧ 2 ≤ q ∧ q ∣ M ∧ qOk q = true := by
  simp only [allTerms, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : 2 ≤ q := of_decide_eq_true ((Bool.and_eq_true_iff.mp h.2.1).1)
  exact ⟨by omega,h2,h.2.2,h.2.1⟩

def termsSmall (cap M : Nat) : List Nat := (allTerms M).filter fun q => decide (q ≤ cap)
def termsLarge (cap M : Nat) : List Nat := (allTerms M).filter fun q => !decide (q ≤ cap)

theorem small_bound (cap M : Nat) :
    scale * ((termsSmall cap M).map (M / ·)).sum ≤ M * smallWeightAt cap M := by
  rw [smallWeightAt, sum_mul, sum_mul]
  refine Nat.le_trans (sum_mono _ _ (fun q => M * (if q ∣ M then coefficient q else 0)) ?_) ?_
  · intro q hq
    obtain ⟨_,h2,hd,_⟩ := q_mem (List.mem_filter.mp hq).1
    change scale * (M/q) ≤ M * (if q ∣ M then coefficient q else 0)
    rw [if_pos hd]
    have he := Nat.div_mul_cancel hd
    calc scale * (M/q) ≤ (coefficient q * q) * (M/q) := Nat.mul_le_mul_right _ (small_coefficient (by omega))
      _ = M * coefficient q := by rw [Nat.mul_assoc, Nat.mul_comm q, he, Nat.mul_comm]
  · apply sum_le_of_nodup_subset
    · exact (List.nodup_range.filter _).filter _
    · intro q hq
      obtain ⟨hm,hc⟩ := List.mem_filter.mp hq
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (of_decide_eq_true hc)), (q_mem hm).2.2.2⟩

private theorem large_quot {cap : Nat} (M : Nat) {q : Nat} (hq : q ∈ termsLarge cap M) :
    0 < M / q ∧ M / q ≤ M / (cap+1) := by
  obtain ⟨hq', hcap⟩ := List.mem_filter.mp hq
  have hqgt : cap < q := by simpa using hcap
  obtain ⟨hle,h2,_,_⟩ := q_mem hq'
  exact ⟨Nat.div_pos hle (by omega), Nat.div_le_div_left (by omega) (Nat.succ_pos _)⟩

private theorem large_inj {cap M q s : Nat} (hq : q ∈ termsLarge cap M) (hs : s ∈ termsLarge cap M)
    (h : M / q = M / s) : q = s := by
  have hmq := Nat.div_mul_cancel (q_mem (List.mem_filter.mp hq).1).2.2.1
  have hms := Nat.div_mul_cancel (q_mem (List.mem_filter.mp hs).1).2.2.1
  rw [← h] at hms
  exact Nat.mul_left_cancel (large_quot M hq).1 (hmq.trans hms.symm)

private theorem sum_iota (t : Nat) : 2 * (List.range (t+1)).sum = t * (t+1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [List.range_succ (n := t+1), sum_append]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_add]
    rw [ih]
    simp only [Nat.mul_succ, Nat.succ_mul]
    omega

theorem tail_bound (cap M : Nat) :
    2 * ((termsLarge cap M).map (M / ·)).sum ≤ (M / (cap+1)) * (M / (cap+1) + 1) := by
  have hl : ((termsLarge cap M).map (M / ·)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact ((List.nodup_range.filter _).filter _).imp_of_mem fun ha hb hne he => hne (large_inj ha hb he)
  have hh : ∀ x ∈ (termsLarge cap M).map (M / ·), x ∈ List.range (M/(cap+1)+1) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.lt_succ_of_le (large_quot M hq).2)
  have hle := Nat.mul_le_mul_left 2 (sum_le_of_nodup_subset id hl hh)
  simp only [List.map_id_fun, id_eq] at hle
  rw [sum_iota] at hle
  exact hle

private theorem tail_scaled (M : Nat) (hm : M < limit) :
    scale * ((termsLarge cap M).map (M / ·)).sum ≤ 249613 * M := by
  let t := M / (cap+1)
  have ht : t ≤ 487 := by simp [t,cap,limit] at hm ⊢; omega
  have htM : (cap+1)*t ≤ M := by
    dsimp [t]
    have h := Nat.mod_add_div M (cap+1)
    omega
  have h0 := tail_bound cap M
  change 2 * ((termsLarge cap M).map (M / ·)).sum ≤ t * (t+1) at h0
  have hk : scale * 488 ≤ 2 * (cap+1) * 249613 := by decide
  have hpos : 0 < 2 * (cap+1) := by decide
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    (2 * (cap+1)) * (scale * ((termsLarge cap M).map (M / ·)).sum) =
      ((cap+1) * scale) * (2 * ((termsLarge cap M).map (M / ·)).sum) := by ac_rfl
    _ ≤ ((cap+1) * scale) * (t * (t+1)) := Nat.mul_le_mul_left _ h0
    _ = ((cap+1)*t) * (scale * (t+1)) := by ac_rfl
    _ ≤ M * (scale * 488) := Nat.mul_le_mul htM (Nat.mul_le_mul_left _ (by omega))
    _ ≤ M * (2 * (cap+1) * 249613) := Nat.mul_le_mul_left _ hk
    _ = (2 * (cap+1)) * (249613 * M) := by ac_rfl

theorem prefilter_complete {M : Nat} (hp : 0 < M) (hm : M < limit)
    (hbudget : 2*M ≤ poolSum (2*M)) : cutoff ≤ smallWeight M := by
  rw [even_budget M hp, sum_map_partition (allTerms M) (fun q => decide (q ≤ cap))] at hbudget
  have hs := small_bound cap M
  have hl := tail_scaled M hm
  have h := Nat.mul_le_mul_left scale hbudget
  change scale * (2*M) ≤ scale * (((termsSmall cap M).map (M / ·)).sum + ((termsLarge cap M).map (M / ·)).sum) at h
  rw [Nat.mul_add] at h
  have hh := Nat.le_trans h (Nat.add_le_add hs hl)
  have hh' : M * (2*scale) ≤ M * (smallWeight M + 249613) := by
    rw [Nat.mul_add, Nat.mul_comm M 249613, ← show scale * (2*M) = M * (2*scale) by ac_rfl]
    exact hh
  have hh'' := Nat.le_of_mul_le_mul_left hh' hp
  unfold cutoff
  omega

/-- A shard can choose its stride cap and tail allowance. The inequality
is checked at its upper endpoint; no assumption is made about which tail
quotients actually occur. -/
theorem prefilter_at {cap hi slack M : Nat} (hp : 0 < M) (hm : M < hi)
    (hk : scale * ((hi-1)/(cap+1)+1) ≤ 2*(cap+1)*slack)
    (hbudget : 2*M ≤ poolSum (2*M)) : 2*scale-slack ≤ smallWeightAt cap M := by
  let t := M / (cap+1)
  have ht : t ≤ (hi-1)/(cap+1) := Nat.div_le_div_right (by omega)
  have htM : (cap+1)*t ≤ M := by
    dsimp [t]
    have h := Nat.mod_add_div M (cap+1)
    omega
  have h0 := tail_bound cap M
  change 2 * ((termsLarge cap M).map (M / ·)).sum ≤ t * (t+1) at h0
  have ht' : scale * (t+1) ≤ 2*(cap+1)*slack :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht _)) hk
  have hpos : 0 < 2*(cap+1) := Nat.mul_pos (by decide) (by omega)
  have htail : scale * ((termsLarge cap M).map (M / ·)).sum ≤ slack * M := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      (2*(cap+1)) * (scale * ((termsLarge cap M).map (M / ·)).sum) =
        ((cap+1)*scale) * (2 * ((termsLarge cap M).map (M / ·)).sum) := by ac_rfl
      _ ≤ ((cap+1)*scale) * (t * (t+1)) := Nat.mul_le_mul_left _ h0
      _ = ((cap+1)*t) * (scale*(t+1)) := by ac_rfl
      _ ≤ M * (2*(cap+1)*slack) := Nat.mul_le_mul htM ht'
      _ = (2*(cap+1)) * (slack*M) := by ac_rfl
  rw [even_budget M hp, sum_map_partition (allTerms M) (fun q => decide (q ≤ cap))] at hbudget
  have hs := small_bound cap M
  have h := Nat.mul_le_mul_left scale hbudget
  change scale * (2*M) ≤ scale * (((termsSmall cap M).map (M / ·)).sum + ((termsLarge cap M).map (M / ·)).sum) at h
  rw [Nat.mul_add] at h
  have hh := Nat.le_trans h (Nat.add_le_add hs htail)
  have hh' : M * (2*scale) ≤ M * (smallWeightAt cap M + slack) := by
    rw [Nat.mul_add, Nat.mul_comm M slack, ← show scale * (2*M) = M * (2*scale) by ac_rfl]
    exact hh
  have := Nat.le_of_mul_le_mul_left hh' hp
  omega

#print axioms prefilter_at

#print axioms prefilter_complete

end Erdos273.Candidate
