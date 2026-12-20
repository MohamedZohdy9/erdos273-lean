import Erdos273.Candidate.Finish

namespace Erdos273

/-- Any verified candidate key coverage and valid scalar rows yield the
finite period theorem. The completeness premise is discharged separately. -/
theorem period_bound_of_table (rows : List Row) (hr : ∀ r ∈ rows, r.Valid)
    (hk : Candidate.EvenCompleteOn (rows.map Row.period) 1 Candidate.limit)
    {L : Nat} (hL : 0 < L) (hb : L < 1000000) (a : Nat → Nat) : ¬ CoversPeriod L a := by
  intro hc
  have hmem := Candidate.period_key _ hk hL hb (cover_implies_candidate hL hc)
  obtain ⟨r, hrow, he⟩ := List.mem_map.mp hmem
  exact row_excludes_period (hr r hrow) a (he ▸ hc)

abbrev ResidueClass := Nat × Nat

def coverLCM (classes : List ResidueClass) : Nat :=
  (classes.map Prod.fst).foldr Nat.lcm 1

theorem modulus_dvd_coverLCM (classes : List ResidueClass) {c : ResidueClass} (hc : c ∈ classes) :
    c.1 ∣ coverLCM classes := by
  induction classes with
  | nil => simp at hc
  | cons d ds ih =>
    change c.1 ∣ d.1.lcm (coverLCM ds)
    rcases List.mem_cons.mp hc with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem coverLCM_pos (classes : List ResidueClass) (hp : ∀ c ∈ classes, eligible c.1) :
    0 < coverLCM classes := by
  induction classes with
  | nil => decide
  | cons c cs ih =>
    have hc := (hp c List.mem_cons_self).1
    exact Nat.lcm_pos (show 0 < c.1 by omega) (ih (fun d hd => hp d (List.mem_cons_of_mem _ hd)))

/-- An arbitrary integer covering, with residues represented naturally.
This imposes no residue restriction: every congruence class for a positive
modulus has a natural representative. -/
def CoversIntegers (classes : List ResidueClass) : Prop :=
  ∀ x : Int, ∃ c ∈ classes, x % (c.1 : Int) = (c.2 : Int) % (c.1 : Int)

private def residues (classes : List ResidueClass) (m : Nat) : Nat :=
  ((classes.find? fun c => c.1 == m).map Prod.snd).getD 0

private theorem find_class (classes : List ResidueClass) (c : ResidueClass) (hc : c ∈ classes)
    (hn : classes.Pairwise (fun c d => c.1 ≠ d.1)) :
    (classes.find? fun d => d.1 == c.1) = some c := by
  induction classes with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | h
    · simp
    · have hh := (List.pairwise_cons.mp hn).1 c h
      rw [List.find?_cons]
      have hne : (d.1 == c.1) = false := by simpa using hh
      rw [hne]
      exact ih h (List.pairwise_cons.mp hn).2

theorem period_cover_of_integer_cover (classes : List ResidueClass)
    (he : ∀ c ∈ classes, eligible c.1) (hd : classes.Pairwise (fun c d => c.1 ≠ d.1))
    (hc : CoversIntegers classes) : CoversPeriod (coverLCM classes) (residues classes) := by
  intro x _
  obtain ⟨⟨m,r⟩,hr,hh⟩ := hc (x : Int)
  have hs := find_class classes (m,r) hr hd
  have hm : residues classes m = r := by simp [residues, hs]
  have hh' : x % m = r % m := by
    change (x : Int) % (m : Int) = (r : Int) % (m : Int) at hh
    exact Int.ofNat_inj.mp (by simpa only [Int.natCast_emod] using hh)
  exact List.any_eq_true.mpr ⟨m, (mem_pool_iff (coverLCM_pos classes he)).mpr
    ⟨he (m,r) hr, modulus_dvd_coverLCM classes hr⟩, by simp [hit, hm, hh']⟩

/-- Transfer a finite-period exclusion to the LCM of an integer family. -/
theorem integer_bound_of_period_bound
    {bound : Nat}
    (hp : ∀ {L : Nat}, 0 < L → L < bound → ∀ a : Nat → Nat, ¬ CoversPeriod L a)
    (classes : List ResidueClass) (he : ∀ c ∈ classes, eligible c.1)
    (hd : classes.Pairwise (fun c d => c.1 ≠ d.1)) (hc : CoversIntegers classes) :
    bound ≤ coverLCM classes := by
  by_cases hb : coverLCM classes < bound
  · exact False.elim (hp (coverLCM_pos classes he) hb _ (period_cover_of_integer_cover classes he hd hc))
  · omega

#print axioms period_bound_of_table
#print axioms integer_bound_of_period_bound

end Erdos273
