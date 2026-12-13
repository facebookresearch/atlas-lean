# Matrix Game Value

The value of the zero-sum matrix game `A`: the row player's maximin value
`⨆ p, ⨅ q, p.weights ⬝ᵥ (A *ᵥ q.weights)`. Separate facts: this is the left-hand side of
`matrixGame_minimax`, and when `m = 0` or `n = 0` the value is the junk value `0` of an empty
supremum or infimum.
