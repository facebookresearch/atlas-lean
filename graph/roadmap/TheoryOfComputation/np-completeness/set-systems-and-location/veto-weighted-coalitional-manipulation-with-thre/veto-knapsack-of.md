# Veto Knapsack Of

The two-knapsack instance for manipulator weights `ws` and honest veto weights `v` against
the target and `e₁`, `e₂` against its opponents. Let `W = ws.sum` and `M = W + e₁ + e₂ + 1`.
There is one item of weight `w` for each entry `w` in `ws`, followed by two fillers of weights
`v + 1 + M` and `v + 1 + 2 * M`. Every item has value one. The capacities, in order, are
`W + e₂ + M` and `W + e₁ + 2 * M`; the target value is `t`.
