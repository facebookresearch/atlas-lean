# Non Integral Feasible

An instance (`UndirectedFlowWithLowerBoundsInstance`, as for UNDIRECTED FLOW WITH LOWER BOUNDS) consists of a vertex count $n$ (vertices $0, \dots, n - 1$), edge records $(u, v, l, c)$, each the edge $\{u, v\}$ with lower bound $l$ and capacity $c$, a source $s$, a sink $t$ and a requirement $R$. There is a real-valued flow `f` from `s` to `t` that is feasible for the symmetric edge
capacities (it is nonnegative, vanishes off the orientations of the edges, is at most
`c({u, v})` on both orientations of `{u, v}`, and is conserved at every vertex other than `s`
and `t`), uses only one direction of each edge, meets each lower bound in the used direction,
and has net flow into `t` at least `R`.
