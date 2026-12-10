# One bidder’s top value times its interim allocation, weighted by the top mass

Let every `ν j` be a probability law, and let
bidder `i` have `IsFiniteTriangularLawWith (ν i) vi qi`; the other marginals are arbitrary. For an
allocation whose `i`-th coordinate `t ↦ p t i` is measurable with values in `[0, 1]` at every
profile, `vi * qi * interimAlloc (Measure.pi ν) p i vi` equals
`∫ t, (if vi ≤ t i then vi else 0) * p t i ∂(Measure.pi ν)`. Bidder `i` has value above `vi` with
probability zero and value `vi` with probability `qi`; with the product structure this turns the
integral into the product on the left.
