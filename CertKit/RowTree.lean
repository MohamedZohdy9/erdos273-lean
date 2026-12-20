/-
CertKit.RowTree: a small, generic certificate-table scaffold.

A `RowTree α` is a balanced binary tree of certificate rows. Producers emit
rows; `checked` folds a per-row `Bool` check over the tree; `sound` lifts a
checked tree to a per-row statement; `sound_prop` lifts it further to a
proposition via a reflection lemma (`check a = decide (P a)`).

Nothing in this file trusts computed data: every leaf check must be proved,
normally `by decide +kernel` in generated batch modules, so the kernel
re-evaluates each certificate itself. No `native_decide`, no floats, no oracles.
-/

namespace CertKit

/-- Binary tree of certificate rows. The `fork` key is the smallest key of the
right subtree; it guides `lookup` and is not trusted by `checked`. -/
inductive RowTree (α : Type) where
  | leaf : α → RowTree α
  | fork : Nat → RowTree α → RowTree α → RowTree α

namespace RowTree

variable {α : Type}

/-- Fold a per-row boolean check over the tree. -/
def checked (check : α → Bool) : RowTree α → Bool
  | .leaf r => check r
  | .fork _ l r => l.checked check && r.checked check

/-- Combine partition proofs: a fork is checked when both children are.
Generated aggregate modules use this to join batch and chunk proofs without
re-running any check. -/
theorem checked_fork {check : α → Bool} (k : Nat) {l r : RowTree α}
    (hl : l.checked check = true) (hr : r.checked check = true) :
    (fork k l r).checked check = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

/-- The rows of the tree, in tree order. -/
def rows : RowTree α → List α
  | .leaf r => [r]
  | .fork _ l r => l.rows ++ r.rows

/-- A checked tree has every row checked. -/
theorem sound {check : α → Bool} {t : RowTree α} (h : t.checked check = true) :
    ∀ a ∈ t.rows, check a = true := by
  induction t with
  | leaf r =>
      intro a ha
      cases List.mem_singleton.mp ha
      exact h
  | fork k l r ihl ihr =>
      intro a ha
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      cases List.mem_append.mp ha with
      | inl hla => exact ihl hl a hla
      | inr hra => exact ihr hr a hra

/-- Bool-to-Prop lifting: if `check` decides `P`, a checked tree proves `P` of
every row. Supply the reflection lemma for your row type
(`check a = decide (P a)`, usually `rfl`). -/
theorem sound_prop {check : α → Bool} {P : α → Prop} [∀ a, Decidable (P a)]
    (refl : ∀ a, check a = decide (P a)) {t : RowTree α}
    (h : t.checked check = true) {a : α} (ha : a ∈ t.rows) : P a :=
  of_decide_eq_true (by rw [← refl a]; exact sound h a ha)

/-- Keyed search: descend by fork keys, then validate the leaf key. -/
def lookup (key : α → Nat) (n : Nat) : RowTree α → Option α
  | .leaf r => if key r = n then some r else none
  | .fork k l r => if n < k then l.lookup key n else r.lookup key n

/-- A successful lookup in a checked tree returns a checked row with the right
key. No search-order invariant is assumed; the leaf key check validates the hit,
so the tree's fork keys cannot silently return a wrong row. -/
theorem checked_lookup {check : α → Bool} {key : α → Nat} {t : RowTree α} {n : Nat} {r : α}
    (h : t.checked check = true) (found : t.lookup key n = some r) :
    key r = n ∧ check r = true := by
  induction t with
  | leaf row =>
      simp only [lookup] at found
      split at found
      · next he => cases Option.some.inj found; exact ⟨he, h⟩
      · contradiction
  | fork k l r ihl ihr =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      simp only [lookup] at found
      split at found
      · exact ihl hl found
      · exact ihr hr found

/-- Membership test by key. -/
def contains (key : α → Nat) (t : RowTree α) (n : Nat) : Bool :=
  (t.lookup key n).isSome

end RowTree

end CertKit
