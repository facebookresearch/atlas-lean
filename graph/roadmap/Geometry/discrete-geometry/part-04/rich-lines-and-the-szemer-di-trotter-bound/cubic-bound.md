# Cubic bound

The cubic bound for a drawing `D` of `G`: if the two edges at every crossing are disjoint
(`hdisjoint`), every set of edges of `G` with ends in a vertex set `t` and no crossing with both
edges in the set has at most `3 * |t|` elements (`hplanar`), and `G` has at least `4 * |V|` edges
(`hdense`), then `D` has at least `|E| ^ 3 / (64 * |V| ^ 2)` crossings. The proof deletes the first
edge at every crossing that survives in a random vertex sample, which leaves a crossing-free
subdrawing, and averages with `CrossingSampling.cubic_bound`.
