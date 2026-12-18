# A related pair leaves every nonempty proper vertex set of a preconnected relation graph

Let `r` be a relation on `V` whose graph `SimpleGraph.fromRel r`, which joins distinct vertices `x`
and `y` whenever `r x y` or `r y x`, is preconnected, and let `s` be a set of vertices with `u ∈ s`
and `v ∉ s`. Then some `x ∈ s` and `y ∉ s` satisfy `r x y` or `r y x`. For the support of a weight
matrix `W`, with `r x y` the relation `0 < W x y`, this is an edge of positive weight leaving `s`.

## Sources

- derived here, from `SimpleGraph.Preconnected.exists_adj_of_mem_of_notMem`.
