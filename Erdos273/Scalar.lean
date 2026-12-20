import Erdos273.FastPrime

namespace Erdos273

/-- `(p,e)` with `p` prime and `e` its positive exponent in the period. -/
abbrev Factor := Nat × Nat

def base (f : Factor) := f.1 ^ f.2

def delta (p : Nat) : Nat :=
  if p = 2 then 16 else if p = 3 then 0 else if p = 5 then 36
  else if p = 7 then 42 else if p = 11 then 44 else if p = 13 then 48 else 50

theorem delta_le (p : Nat) : delta p ≤ 50 := by
  unfold delta
  repeat first | split | decide

/-- All tails use the common denominator `(100-d)p^e`. Endpoint at depth
`e+1` is zero. This includes `p=2`; parity is handled by pool eligibility. -/
def tail (f : Factor) (j : Nat) : Nat :=
  if j = 0 then (100 - delta f.1) * base f
  else if j ≤ f.2 then 100 * f.1 ^ (f.2 - j) else 0

theorem tail_one_le_zero (f : Factor) (hp : 2 ≤ f.1) : tail f 1 ≤ tail f 0 := by
  simp only [tail, base, Nat.one_ne_zero, ↓reduceIte]
  split
  · next he =>
      have hd := delta_le f.1
      have hstep : f.2 = (f.2 - 1).succ := by omega
      calc 100 * f.1 ^ (f.2 - 1)
        ≤ ((100 - delta f.1) * f.1) * f.1 ^ (f.2 - 1) :=
          Nat.mul_le_mul_right _ (calc
            100 = 50 * 2 := rfl
            _ ≤ (100 - delta f.1) * f.1 := Nat.mul_le_mul (by omega) hp)
        _ = (100 - delta f.1) * f.1 ^ f.2 := by
          rw [Nat.mul_assoc, Nat.mul_comm f.1, ← Nat.pow_succ, ← hstep]
  · exact Nat.zero_le _

/-- Enumerate exponent tuples, carrying their products. -/
def divisors : List Factor → List (List Nat × Nat)
  | [] => [([], 1)]
  | f :: fs => (List.range (f.2 + 1)).flatMap fun j =>
      (divisors fs).map fun (js, m) => (j :: js, f.1 ^ j * m)

/-- Weighted depth configurations with the product of adjacent tail differences. -/
def depths : List Factor → List (List Nat × Nat)
  | [] => [([], 1)]
  | f :: fs => (List.range (f.2 + 1)).flatMap fun j =>
      (depths fs).map fun (js, mass) => (j :: js, (tail f j - tail f (j + 1)) * mass)

def dominates : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && dominates as bs
  | _, _ => false

abbrev LayerTerms := List (List Nat × Nat)

/-- Each eligible divisor enters the layer of its largest prime. -/
def termsFor (prev : List Factor) (f : Factor) : LayerTerms :=
  (divisors prev).flatMap fun (as, m) =>
    ((List.range f.2).map (· + 1) |>.filter fun j => eligFast (m * f.1 ^ j)).map
      fun j => (as, f.1 ^ (f.2 - j))

def termsOfAux (prev : List Factor) : List Factor → List LayerTerms
  | [] => []
  | f :: fs => termsFor prev f :: termsOfAux (prev ++ [f]) fs

def termsOf (fs : List Factor) := termsOfAux [] fs

/-- Direct sum, rather than the producer's optimized zeta transform. -/
def layer (prev : List Factor) (f : Factor) (terms : LayerTerms) : Nat :=
  ((depths prev).map fun (ts, mass) =>
    let active := ((terms.filter fun (as, _) => dominates as ts).map Prod.snd).sum
    mass * (100 * active - delta f.1 * base f)).sum

/-- Compute the unreduced score given a materialized term list for each layer. -/
def scoreWith (fs : List Factor) (layers : List LayerTerms) : Nat × Nat :=
  let (_, n, d) := (fs.zip layers).foldl (fun (prev, n, d) (f, ts) =>
    (prev ++ [f], n * tail f 0 + layer prev f ts, d * tail f 0)) ([], 0, 1)
  (n, d)

/-- Exact scalar with the producer's unreduced denominator. -/
def score (fs : List Factor) : Nat × Nat := scoreWith fs (termsOf fs)

def ascending : List Nat → Bool
  | [] | [_] => true
  | a :: b :: bs => decide (a < b) && ascending (b :: bs)

structure Row where
  period : Nat
  budget : Nat
  factors : List Factor
  layers : List LayerTerms
  numerator : Nat
  denominator : Nat

/-- Row-local obligations only; no completeness or covering claim here. -/
def Row.ValidAt (bound : Nat) (r : Row) : Prop :=
  0 < r.period ∧ r.period < bound ∧ r.period ≤ r.budget ∧
  ascending (r.factors.map Prod.fst) = true ∧
  r.factors.all (fun f => fastPrime f.1 && decide (0 < f.2)) = true ∧
  (r.factors.foldl (fun n f => n * base f) 1) = r.period ∧
  (((divisors r.factors).filter fun x => eligFast x.2).map (fun x => r.period / x.2)).sum = r.budget ∧
  r.layers = termsOf r.factors ∧
  scoreWith r.factors r.layers = (r.numerator, r.denominator) ∧ r.numerator < r.denominator

abbrev Row.Valid (r : Row) : Prop := r.ValidAt 1000000

instance (bound : Nat) (r : Row) : Decidable (r.ValidAt bound) := by
  unfold Row.ValidAt
  infer_instance

def Row.checkAt (bound : Nat) (r : Row) : Bool := decide (r.ValidAt bound)

def Row.check (r : Row) : Bool := r.checkAt 1000000

theorem Row.check_eq_decide (r : Row) : r.check = decide r.Valid := rfl

/-- The staged layer list is checked against the definition, not trusted. -/
theorem Row.score_eq {r : Row} {bound : Nat} (h : r.ValidAt bound) : score r.factors = (r.numerator, r.denominator) := by
  obtain ⟨_, _, _, _, _, _, _, hl, hs, _⟩ := h
  rw [score, ← hl]
  exact hs

#print axioms tail_one_le_zero
#print axioms Row.score_eq

end Erdos273
