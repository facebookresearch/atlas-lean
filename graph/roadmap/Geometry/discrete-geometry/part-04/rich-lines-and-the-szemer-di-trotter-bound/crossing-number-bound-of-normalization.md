# Crossing Number bound of normalization

The bound `(1 / 64) * |E| ^ 3 / |V| ^ 2 ≤ CrossingNumber G` for a graph `G` with at least
`4 * |V|` edges (`dense`), provided each drawing can be normalized without increasing its crossing
count so that the two edges at every crossing are disjoint (`normalize`), and every crossing-free
set of edges within a vertex set `t` has at most `3 * |t|` elements (`planar`). The proof applies
`cubic_bound` to the normalized drawings.
