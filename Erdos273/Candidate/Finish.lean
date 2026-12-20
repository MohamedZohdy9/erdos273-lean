import Erdos273.Candidate.Packed

namespace Erdos273.Candidate
open Erdos273

/-- A proposed survivor either names a CRT row or supplies factors from
which Lean can check its exact density budget is too small. -/
abbrev Mark := Nat × List Factor

def checkedFactors (L : Nat) (fs : List Factor) : Bool :=
  ascending (fs.map Prod.fst) && fs.all (fun f => fastPrime f.1) && decide (fprod fs = L)

def divisorBudget (L : Nat) (fs : List Factor) : Nat :=
  (((divisors fs).map Prod.snd).filter eligFast |>.map (L / ·)).sum

def markOk (keys : List Nat) (x : Mark) : Bool :=
  keys.contains (2*x.1) ||
    (checkedFactors (2*x.1) x.2 && decide (divisorBudget (2*x.1) x.2 < 2*x.1))

theorem divisorBudget_ge (L : Nat) (fs : List Factor) (hL : 0 < L)
    (hf : checkedFactors L fs = true) : poolSum L ≤ divisorBudget L fs := by
  simp only [checkedFactors, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hs,hp⟩,he⟩ := hf
  have hp' : ∀ f ∈ fs, Prime f.1 := fun f hm => (fastPrime_iff _).mp ((List.all_eq_true.mp hp) f hm)
  have he' : fprod fs = L := he
  have hnd : fs.Pairwise (fun f g => f.1 ≠ g.1) :=
    (List.pairwise_map.mp (ascending_pairwise _ hs)).imp fun h => Nat.ne_of_lt h
  change ((pool L).map (L / ·)).sum ≤ divisorBudget L fs
  apply sum_le_of_nodup_subset
  · exact List.nodup_range.filter _
  · intro m hm
    obtain ⟨hel,hd⟩ := (mem_pool_iff hL).mp hm
    rw [← he'] at hd
    obtain ⟨as,ha⟩ := divisor_complete hp' hnd hd
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(as,m),ha,rfl⟩, (eligFast_iff m).mpr hel⟩

theorem mark_sound (keys : List Nat) (x : Mark) (hpos : 0 < x.1)
    (hs : markOk keys x = true) (hb : 2*x.1 ≤ poolSum (2*x.1)) : 2*x.1 ∈ keys := by
  rcases Bool.or_eq_true_iff.mp hs with h | h
  · simpa using h
  · obtain ⟨hfs,hlt⟩ := Bool.and_eq_true_iff.mp h
    have hle := divisorBudget_ge (2*x.1) x.2 (by omega) hfs
    have hh : divisorBudget (2*x.1) x.2 < 2*x.1 := of_decide_eq_true hlt
    omega

def blockOk (qs keys : List Nat) (lo len : Nat) (xs : List Mark) : Bool :=
  checkBlock qs (xs.map Prod.fst) lo len && xs.all (markOk keys)

def EvenCompleteOn (keys : List Nat) (lo hi : Nat) : Prop :=
  ∀ M, lo ≤ M → M < hi → 0 < M → M < limit → 2*M ≤ poolSum (2*M) → 2*M ∈ keys

theorem blockOk_sound (qs keys : List Nat) (hqs : qs = smallQs) (lo len : Nat) (xs : List Mark)
    (h : blockOk qs keys lo len xs = true) : EvenCompleteOn keys lo (lo+len) := by
  intro M hlo hhi hp hm hb
  obtain ⟨hi,hl⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (block_sound qs _ hqs lo len hi hlo hhi (prefilter_complete hp hm hb))
  rw [← he] at hp hb ⊢
  exact mark_sound keys x hp ((List.all_eq_true.mp hl) x hx) hb

theorem EvenCompleteOn.append {keys : List Nat} {lo mid hi : Nat}
    (h₁ : EvenCompleteOn keys lo mid) (h₂ : EvenCompleteOn keys mid hi) : EvenCompleteOn keys lo hi := by
  intro M ha hb hp hm hd
  by_cases h : M < mid
  · exact h₁ M ha h hp hm hd
  · exact h₂ M (by omega) hb hp hm hd

theorem period_key (keys : List Nat) (hk : EvenCompleteOn keys 1 limit) {L : Nat}
    (hL : 0 < L) (hbound : L < 1000000) (hcan : L ≤ poolSum L) : L ∈ keys := by
  rcases Nat.mod_two_eq_zero_or_one L with he | ho
  · have he' : L = 2*(L/2) := by omega
    have hM : 1 ≤ L/2 := by omega
    have hhi : L/2 < limit := by unfold limit; omega
    rw [he'] at hcan ⊢
    exact hk (L/2) hM hhi hM hhi hcan
  · rw [poolSum_odd ho] at hcan
    omega

#print axioms blockOk_sound
#print axioms period_key

end Erdos273.Candidate
