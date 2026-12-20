import Erdos273Scale.Headline

#check Erdos273.full_exclusion_twenty_two_million
#check @Erdos273.no_cover_below_twenty_two_million
#check @Erdos273.integer_cover_lcm_ge_twenty_two_million

example : Erdos273.ExcludesOn 1 11000000 :=
  Erdos273.full_exclusion_twenty_two_million

example : ∀ {L : Nat}, 0 < L → L < 22000000 → ∀ a : Nat → Nat,
    ¬ Erdos273.CoversPeriod L a := @Erdos273.no_cover_below_twenty_two_million

example (classes : List Erdos273.ResidueClass)
    (he : ∀ c ∈ classes, 4 ≤ c.1 ∧ Erdos273.Prime (c.1 + 1))
    (hd : classes.Pairwise (fun c d => c.1 ≠ d.1))
    (hc : ∀ x : Int, ∃ c ∈ classes, x % (c.1 : Int) = (c.2 : Int) % (c.1 : Int)) :
    22000000 ≤ ((classes.map Prod.fst).foldr Nat.lcm 1) :=
  Erdos273.integer_cover_lcm_ge_twenty_two_million classes he hd hc

#print axioms Erdos273.full_exclusion_twenty_two_million
#print axioms Erdos273.no_cover_below_twenty_two_million
#print axioms Erdos273.integer_cover_lcm_ge_twenty_two_million
