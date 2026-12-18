# Rich lines and the Szemerédi–Trotter bound

The cubic crossing estimate: if `edges` has at least `4 * s.card` elements (`hdense`), every
edge has two distinct ends in `s`, every crossing has four distinct corners in `s`, and every
vertex subset `t ⊆ s` satisfies the planar deletion bound (the edges with both ends in `t` number
at most `3 * t.card` plus the crossings with all four corners in `t`), then
`edges.card ^ 3 / (64 * s.card ^ 2) ≤ crossings.card`. The density hypothesis is essential: a
graph with two vertices, one edge and no crossings satisfies all the other hypotheses but not the
conclusion. The proof averages the deletion bound over random subsets of `s` in which each vertex
is kept independently with probability `4 * s.card / edges.card`.
