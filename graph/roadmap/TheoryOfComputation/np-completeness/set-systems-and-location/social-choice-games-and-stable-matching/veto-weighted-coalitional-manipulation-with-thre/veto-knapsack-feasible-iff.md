# The weight split as MULTIPLE KNAPSACK

`vetoKnapsack S ws p` with target
`ws.length + 2` is feasible exactly when some sublist `s` of `ws` satisfies
`vetoCount S p < vetoCount S (lowOpponent p) + s.sum` and
`vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum)`.
