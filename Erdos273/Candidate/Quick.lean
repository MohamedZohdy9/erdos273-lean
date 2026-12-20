import Erdos273.Candidate.Finish

namespace Erdos273.Candidate
open Erdos273

/-- False positives are safe here: only an upper bound on density is needed. -/
def quickElig (m : Nat) : Bool := decide (4 ≤ m) && trial (m+1) 2 24

theorem eligible_quick {m : Nat} (he : eligible m) : quickElig m = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true he.1, (trial_iff _ _ _).mpr ?_⟩
  intro k hk _ hs hz
  have hm := Nat.mul_le_mul_left k hk
  exact he.2.2 k hk (by omega) (Nat.dvd_of_mod_eq_zero hz)

def quickBudget (L : Nat) (fs : List Factor) : Nat :=
  (((divisors fs).map Prod.snd).filter quickElig |>.map (L / ·)).sum

def quickMarkOk (keys : List Nat) (x : Mark) : Bool :=
  keys.contains (2*x.1) || (checkedFactors (2*x.1) x.2 &&
    (decide (quickBudget (2*x.1) x.2 < 2*x.1) || decide (divisorBudget (2*x.1) x.2 < 2*x.1)))

private theorem quickBudget_ge (L : Nat) (fs : List Factor) (hL : 0 < L)
    (hf : checkedFactors L fs = true) : poolSum L ≤ quickBudget L fs := by
  simp only [checkedFactors, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hs,hp⟩,he⟩ := hf
  have hp' : ∀ f ∈ fs, Prime f.1 := fun f hm => (fastPrime_iff _).mp ((List.all_eq_true.mp hp) f hm)
  have hnd : fs.Pairwise (fun f g => f.1 ≠ g.1) :=
    (List.pairwise_map.mp (ascending_pairwise _ hs)).imp fun h => Nat.ne_of_lt h
  change ((pool L).map (L / ·)).sum ≤ quickBudget L fs
  apply sum_le_of_nodup_subset
  · exact List.nodup_range.filter _
  · intro m hm
    obtain ⟨hel,hd⟩ := (mem_pool_iff hL).mp hm
    rw [← he] at hd
    obtain ⟨as,ha⟩ := divisor_complete hp' hnd hd
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(as,m),ha,rfl⟩, eligible_quick hel⟩

theorem quickMark_sound (keys : List Nat) (x : Mark) (hpos : 0 < x.1)
    (hs : quickMarkOk keys x = true) (hb : 2*x.1 ≤ poolSum (2*x.1)) : 2*x.1 ∈ keys := by
  rcases Bool.or_eq_true_iff.mp hs with h | h
  · simpa using h
  · obtain ⟨hfs,hlt⟩ := Bool.and_eq_true_iff.mp h
    rcases Bool.or_eq_true_iff.mp hlt with h | h
    · have hle := quickBudget_ge (2*x.1) x.2 (by omega) hfs
      have hh : quickBudget (2*x.1) x.2 < 2*x.1 := of_decide_eq_true h
      omega
    · have hle := divisorBudget_ge (2*x.1) x.2 (by omega) hfs
      have hh : divisorBudget (2*x.1) x.2 < 2*x.1 := of_decide_eq_true h
      omega

theorem blockQuick_sound (qs keys : List Nat) (hqs : qs = smallQs) (lo len : Nat) (xs : List Mark)
    (hs : checkBlock qs (xs.map Prod.fst) lo len = true)
    (hq : xs.all (quickMarkOk keys) = true) : EvenCompleteOn keys lo (lo+len) := by
  intro M hlo hhi hp hm hb
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (block_sound qs _ hqs lo len hs hlo hhi (prefilter_complete hp hm hb))
  rw [← he] at hp hb ⊢
  exact quickMark_sound keys x hp ((List.all_eq_true.mp hq) x hx) hb

#print axioms blockQuick_sound

end Erdos273.Candidate
