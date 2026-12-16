# Conjecture

`ex(n;F)` is the maximum number of edges among graphs on exactly `n` vertices
that contain no member of `F` as a (not necessarily induced) subgraph, i.e. no
injective adjacency-preserving map. The comparison `ex(n;G) ≤ C * ex(n;F)` for
all large `n` is expressed without imposing an arbitrary value on the empty
maximum: it is equivalent to requiring that every `n`-vertex graph avoiding
`{G}` has its edge count bounded by `C` times the edge count of some
`n`-vertex graph avoiding `F`; when both feasible sets are empty the
condition holds vacuously, and when only the `F`-feasible set is empty it
fails for any witnessing `Ga`, matching the lattice supremum behaviour
without assigning the unsupported fallback value `0`.
