import Erdos273.Candidate.FastPacked
import Erdos273.ScaledScalar
import Erdos273.Headline

namespace Erdos273.Candidate
open Erdos273

structure CertifiedMark where
  half : Nat
  factors : List Factor
  reject : Nat → Nat

def certifiedBudget (L : Nat) (fs : List Factor) (reject : Nat → Nat) : Nat :=
  (((divisors fs).map Prod.snd).filter (certifiedElig reject) |>.map (L / ·)).sum

def certifiedMarkOk (keys : List Nat) (x : CertifiedMark) : Bool :=
  keys.contains (2*x.half) || (checkedFactors (2*x.half) x.factors &&
    decide (certifiedBudget (2*x.half) x.factors x.reject < 2*x.half))

private theorem certifiedBudget_ge (L : Nat) (fs : List Factor) (reject : Nat → Nat)
    (hL : 0 < L) (hf : checkedFactors L fs = true) : poolSum L ≤ certifiedBudget L fs reject := by
  simp only [checkedFactors, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hs,hp⟩,he⟩ := hf
  have hp' : ∀ f ∈ fs, Prime f.1 := fun f hm => (fastPrime_iff _).mp ((List.all_eq_true.mp hp) f hm)
  have hnd : fs.Pairwise (fun f g => f.1 ≠ g.1) :=
    (List.pairwise_map.mp (ascending_pairwise _ hs)).imp fun h => Nat.ne_of_lt h
  change ((pool L).map (L / ·)).sum ≤ certifiedBudget L fs reject
  apply sum_le_of_nodup_subset
  · exact List.nodup_range.filter _
  · intro m hm
    obtain ⟨hel,hd⟩ := (mem_pool_iff hL).mp hm
    rw [← he] at hd
    obtain ⟨as,ha⟩ := divisor_complete hp' hnd hd
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(as,m),ha,rfl⟩, eligible_certified reject hel⟩

theorem certifiedMark_sound (keys : List Nat) (x : CertifiedMark) (hpos : 0 < x.half)
    (hs : certifiedMarkOk keys x = true) (hb : 2*x.half ≤ poolSum (2*x.half)) : 2*x.half ∈ keys := by
  rcases Bool.or_eq_true_iff.mp hs with h | h
  · simpa using h
  · obtain ⟨hfs,hlt⟩ := Bool.and_eq_true_iff.mp h
    have hle := certifiedBudget_ge (2*x.half) x.factors x.reject (by omega) hfs
    have hh : certifiedBudget (2*x.half) x.factors x.reject < 2*x.half := of_decide_eq_true hlt
    omega

theorem certifiedBlock_sound (cap slack : Nat) (qs keys : List Nat) (hqs : qs = smallQsAt cap)
    (hc : scale*(cap+1) < radix) (lo len : Nat) (xs : List CertifiedMark)
    (hk : scale * ((lo+len-1)/(cap+1)+1) ≤ 2*(cap+1)*slack)
    (hs : fastCheckBlock (2*scale-slack) qs (xs.map CertifiedMark.half) lo len = true)
    (hq : xs.all (certifiedMarkOk keys) = true) : CompleteOn keys lo (lo+len) := by
  intro M hlo hhi hp hb
  obtain ⟨x,hx,he⟩ := List.mem_map.mp
    (fastBlock_sound cap slack qs _ hqs hc lo len hs hlo hhi (prefilter_at hp hhi hk hb))
  rw [← he] at hp hb ⊢
  exact certifiedMark_sound keys x hp ((List.all_eq_true.mp hq) x hx) hb

end Erdos273.Candidate

namespace Erdos273

/-- Carry only an opaque exclusion lemma across shard boundaries. -/
def ExcludesOn (lo hi : Nat) : Prop :=
  ∀ M, lo ≤ M → M < hi → 0 < M → ∀ a : Nat → Nat, ¬ CoversPeriod (2*M) a

theorem excludesOn_join {lo mid hi : Nat} (lhs : ExcludesOn lo mid) (rhs : ExcludesOn mid hi) :
    ExcludesOn lo hi := by
  intro M hl hh hp a
  by_cases h : M < mid
  · exact lhs M hl h hp a
  · exact rhs M (by omega) hh hp a

theorem excludesOn_of_rows (bound lo hi : Nat) (rows : List CertifiedRow)
    (hrows : ∀ r ∈ rows, r.Valid bound)
    (hcover : Candidate.CompleteOn (rows.map CertifiedRow.period) lo hi) : ExcludesOn lo hi := by
  intro M hlo hhi hp a h
  have hp' : 0 < 2*M := by omega
  have hm := hcover M hlo hhi hp (cover_implies_candidate hp' h)
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
  exact certifiedRow_excludes (hrows r hr) a (he ▸ h)

theorem excludes_of_even {hi L : Nat} (h : ExcludesOn 1 hi) (hL : 0 < L) (hb : L < 2*hi)
    (a : Nat → Nat) : ¬ CoversPeriod L a := by
  rcases Nat.mod_two_eq_zero_or_one L with he | ho
  · have he' : L = 2*(L/2) := by omega
    rw [he']
    exact h (L/2) (by omega) (by omega) (by omega) a
  · intro hc
    have hd := cover_implies_candidate hL hc
    rw [poolSum_odd ho] at hd
    omega

#print axioms Candidate.certifiedBlock_sound
#print axioms excludesOn_of_rows
#print axioms excludes_of_even

end Erdos273
