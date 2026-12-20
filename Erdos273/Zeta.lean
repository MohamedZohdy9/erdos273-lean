import Erdos273.Scalar

namespace Erdos273

private def active (terms : LayerTerms) (ts : List Nat) : Nat :=
  ((terms.filter fun k => dominates k.1 ts).map Prod.snd).sum

private def slice (j : Nat) : LayerTerms → LayerTerms
  | [] => []
  | ([],_) :: xs => slice j xs
  | (k::ks,v) :: xs => if k = j then (ks,v) :: slice j xs else slice j xs

private def sliceBelow : LayerTerms → Nat → List Nat → Nat
  | [], _, _ => 0
  | ([],_)::xs, j, ts => sliceBelow xs j ts
  | (k::ks,v)::xs, j, ts =>
    (if decide (k < j) && dominates ks ts then v else 0) + sliceBelow xs j ts

private theorem partial_zero (xs : LayerTerms) (ts : List Nat) : sliceBelow xs 0 ts = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨as,v⟩ := x
    cases as <;> simp [sliceBelow, ih]

private theorem partial_next (xs : LayerTerms) (j : Nat) (ts : List Nat) :
    sliceBelow xs (j+1) ts = sliceBelow xs j ts + active (slice j xs) ts := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨as,v⟩ := x
    cases as with
    | nil => simpa [sliceBelow, slice] using ih
    | cons k ks =>
      by_cases h : dominates ks ts = true
      · by_cases hk : k = j
        · subst k
          simp [sliceBelow, active, slice, h] at ih ⊢
          omega
        · have hlt : (k < j+1) ↔ (k < j) := by omega
          simp only [sliceBelow, h, Bool.and_true, slice, if_neg hk]
          simp only [hlt, ih]
          omega
      · have hf : dominates ks ts = false := Bool.eq_false_iff.mpr h
        by_cases hk : k = j <;> simp [sliceBelow, active, slice, hk, hf] at ih ⊢ <;> omega

private theorem active_partial (xs : LayerTerms) (j : Nat) (ts : List Nat) :
    active xs (j::ts) = sliceBelow xs (j+1) ts := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨as,v⟩ := x
    cases as with
    | nil => simpa [active, sliceBelow, dominates] using ih
    | cons k ks =>
      have hh : (k ≤ j) ↔ (k < j+1) := by omega
      cases he : dominates ks ts <;> by_cases hk : k ≤ j <;>
        simp [active, sliceBelow, dominates, hh.symm, hk, he] at ih ⊢ <;> omega

private theorem zip_map_same {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ)
    (xs : List α) : List.zipWith f (xs.map g) (xs.map h) = xs.map (fun x => f (g x) (h x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private def planes (emit : Nat → List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | count+1, j, acc =>
    let t := List.zipWith (·+·) acc (emit j)
    t ++ planes emit count (j+1) t

/-- Multidimensional prefix sum. Each plane is transformed recursively,
then accumulated once along this axis. Output order is `depths` order. -/
def zetaGrid : List Factor → LayerTerms → List Nat
  | [], terms => [active terms []]
  | f::fs, terms => planes (fun j => zetaGrid fs (slice j terms)) (f.2+1) 0
    ((depths fs).map fun _ => 0)

private theorem planes_eq (emit : Nat → List Nat) (xs : LayerTerms) (grid : List (List Nat × Nat))
    (h : ∀ j, emit j = grid.map (fun t => active (slice j xs) t.1)) (count j : Nat) :
    planes emit count j (grid.map fun t => sliceBelow xs j t.1) =
      (List.range' j count).flatMap (fun i => grid.map (fun t => active xs (i::t.1))) := by
  induction count generalizing j with
  | zero => rfl
  | succ count ih =>
    rw [planes, h j, zip_map_same]
    simp only [← partial_next]
    rw [ih (j+1), List.range'_succ, List.flatMap_cons]
    simp only [active_partial]

theorem zetaGrid_eq (fs : List Factor) (xs : LayerTerms) :
    zetaGrid fs xs = (depths fs).map (fun t => active xs t.1) := by
  induction fs generalizing xs with
  | nil => rfl
  | cons f fs ih =>
    rw [zetaGrid, show ((depths fs).map (fun _ => 0)) = (depths fs).map (fun t => sliceBelow xs 0 t.1) by
      simp only [partial_zero], planes_eq _ _ _ (fun j => ih (slice j xs)), depths, List.range_eq_range', List.map_flatMap]
    congr 1
    funext j
    simp only [List.map_map]
    rfl

def layerZeta (prev : List Factor) (f : Factor) (terms : LayerTerms) : Nat :=
  (List.zipWith (fun t v => t.2 * (100*v-delta f.1*base f)) (depths prev) (zetaGrid prev terms)).sum

theorem layerZeta_eq (prev : List Factor) (f : Factor) (terms : LayerTerms) :
    layerZeta prev f terms = layer prev f terms := by
  have h := zip_map_same (fun (t : List Nat × Nat) v => t.2 * (100*v-delta f.1*base f))
    id (fun t => active terms t.1) (depths prev)
  simp only [List.map_id_fun, id_eq] at h
  rw [layerZeta, zetaGrid_eq, h]
  rfl

def scoreWithZeta (fs : List Factor) (layers : List LayerTerms) : Nat × Nat :=
  let (_, n, d) := (fs.zip layers).foldl (fun (prev, n, d) (f, ts) =>
    (prev ++ [f], n * tail f 0 + layerZeta prev f ts, d * tail f 0)) ([], 0, 1)
  (n,d)

theorem scoreWithZeta_eq (fs : List Factor) (layers : List LayerTerms) :
    scoreWithZeta fs layers = scoreWith fs layers := by
  simp only [scoreWithZeta, scoreWith, layerZeta_eq]

#print axioms zetaGrid_eq
#print axioms scoreWithZeta_eq

end Erdos273
