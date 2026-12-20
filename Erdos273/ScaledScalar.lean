import Erdos273.Candidate.Finish
import Erdos273.Zeta

namespace Erdos273

/-- A producer may suggest a divisor. It is checked against the actual
query, so a missing or wrong suggestion can only retain extra moduli. -/
def certifiedElig (suggest : Nat → Nat) (m : Nat) : Bool :=
  decide (4 ≤ m) && decide (m % 2 = 0) &&
    let d := suggest m
    !(decide (2 ≤ d) && decide (d < m+1) && decide ((m+1) % d = 0))

theorem eligible_certified (suggest : Nat → Nat) {m : Nat} (h : eligible m) :
    certifiedElig suggest m = true := by
  simp only [certifiedElig, decide_eq_true h.1, decide_eq_true (eligible_even h), Bool.true_and,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases h1 : 2 ≤ suggest m
  · by_cases h2 : suggest m < m+1
    · exact Or.inr (fun hd => h.2.2 _ h1 h2 (Nat.dvd_of_mod_eq_zero hd))
    · exact Or.inl (Or.inr h2)
  · exact Or.inl (Or.inl h1)

private theorem filter_sub {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x, p x = true → q x = true) : (xs.filter p).Sublist (xs.filter q) := by
  rw [← show xs.filter (fun x => p x && q x) = xs.filter p from by
    apply List.filter_congr
    intro x _
    cases hp : p x
    · rfl
    · simp [h x hp]]
  rw [← List.filter_filter]
  exact List.filter_sublist

private theorem flatMap_sub {α β : Type} (f g : α → List β) (xs : List α)
    (h : ∀ x, (f x).Sublist (g x)) : (xs.flatMap f).Sublist (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x).append ih

private theorem sum_sub {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => simp
  | cons a h ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons₂ a h ih => exact Nat.add_le_add_left ih _

private theorem sum_map_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

def termsForBy (keep : Nat → Bool) (prev : List Factor) (f : Factor) : LayerTerms :=
  (divisors prev).flatMap fun (as, m) =>
    ((List.range f.2).map (· + 1) |>.filter fun j => keep (m * f.1 ^ j)).map
      fun j => (as, f.1 ^ (f.2 - j))

def termsAuxBy (keep : Nat → Bool) (prev : List Factor) : List Factor → List LayerTerms
  | [] => []
  | f :: fs => termsForBy keep prev f :: termsAuxBy keep (prev ++ [f]) fs

private theorem termsFor_sub (keep : Nat → Bool) (h : ∀ m, eligible m → keep m = true)
    (prev : List Factor) (f : Factor) : (termsFor prev f).Sublist (termsForBy keep prev f) := by
  unfold termsFor termsForBy
  apply flatMap_sub
  intro x
  exact (filter_sub _ _ _ (fun j hj => h _ ((eligFast_iff (x.2 * f.1 ^ j)).mp hj))).map _

private theorem layer_le (prev : List Factor) (f : Factor) {as bs : LayerTerms} (h : as.Sublist bs) :
    layer prev f as ≤ layer prev f bs := by
  unfold layer
  apply sum_map_mono
  intro x _
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul_left
  exact sum_sub ((h.filter (fun k => dominates k.1 x.1)).map Prod.snd)

private def step (z : List Factor × Nat × Nat) (ft : Factor × LayerTerms) : List Factor × Nat × Nat :=
  (z.1 ++ [ft.1], z.2.1 * tail ft.1 0 + layer z.1 ft.1 ft.2, z.2.2 * tail ft.1 0)

private theorem fold_bound (keep : Nat → Bool) (h : ∀ m, eligible m → keep m = true)
    (prev fs : List Factor) (n N d : Nat) (hn : n ≤ N) :
    let a := (fs.zip (termsOfAux prev fs)).foldl step (prev,n,d)
    let b := (fs.zip (termsAuxBy keep prev fs)).foldl step (prev,N,d)
    a.2.1 ≤ b.2.1 ∧ a.2.2 = b.2.2 := by
  induction fs generalizing prev n N d with
  | nil => exact ⟨hn,rfl⟩
  | cons f fs ih =>
    simp only [termsOfAux, termsAuxBy, List.zip_cons_cons, List.foldl_cons, step]
    exact ih (prev ++ [f]) _ _ _ (Nat.add_le_add (Nat.mul_le_mul_right _ hn)
      (layer_le prev f (termsFor_sub keep h prev f)))

def certifiedScore (fs : List Factor) (suggest : Nat → Nat) : Nat × Nat :=
  scoreWithZeta fs (termsAuxBy (certifiedElig suggest) [] fs)

theorem score_le_certified (fs : List Factor) (suggest : Nat → Nat) :
    (score fs).1 ≤ (certifiedScore fs suggest).1 ∧ (score fs).2 = (certifiedScore fs suggest).2 := by
  simpa only [score, certifiedScore, scoreWithZeta_eq, scoreWith, termsOf, step] using
    fold_bound _ (fun _ => eligible_certified suggest) [] fs 0 0 1 (Nat.le_refl _)

structure CertifiedRow where
  period : Nat
  factors : List Factor
  reject : Nat → Nat
  numerator : Nat
  denominator : Nat

def CertifiedRow.Valid (bound : Nat) (r : CertifiedRow) : Prop :=
  0 < r.period ∧ r.period < bound ∧
    Candidate.checkedFactors r.period r.factors = true ∧
    certifiedScore r.factors r.reject = (r.numerator,r.denominator) ∧ r.numerator < r.denominator

instance (bound : Nat) (r : CertifiedRow) : Decidable (r.Valid bound) := by
  unfold CertifiedRow.Valid
  infer_instance

theorem certifiedRow_excludes {r : CertifiedRow} {bound : Nat} (hr : r.Valid bound) (a : Nat → Nat) :
    ¬ CoversPeriod r.period a := by
  obtain ⟨hp, _, hf, hs, hl⟩ := hr
  have ⟨hn,hd⟩ := score_le_certified r.factors r.reject
  rw [hs] at hn hd
  simp only [Candidate.checkedFactors, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hsort, hprimes⟩,hprod⟩ := hf
  have hprime : ∀ f ∈ r.factors, Prime f.1 := fun f hm =>
    (fastPrime_iff _).mp ((List.all_eq_true.mp hprimes) f hm)
  have hnd : r.factors.Pairwise (fun f g => f.1 ≠ g.1) :=
    (List.pairwise_map.mp (ascending_pairwise _ hsort)).imp fun h => Nat.ne_of_lt h
  rw [← hprod]
  exact scalar_excludes_period a r.factors hprime hnd (by simpa only [hd] using Nat.lt_of_le_of_lt hn hl)
    (hprod.symm ▸ hp)

#print axioms eligible_certified
#print axioms score_le_certified
#print axioms certifiedRow_excludes

end Erdos273
