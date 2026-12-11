# Barabási–Albert preferential attachment model

The Barabási–Albert preferential attachment model with out-degree `m ≥ 1`, in the
Bollobás–Riordan–Spencer–Tusnády linearized chord diagram (LCD) formulation: the sequence of
laws `P t` of the growing random multigraph `G_m⁽ᵗ⁺¹⁾` with `t + 1` vertices and
`m * (t + 1)` edges.

Conventions (derived here): vertices are `Fin (t + 1)` and edges `Fin (m * (t + 1))`; the
arriving vertex is `Fin.last _`; each new edge is oriented out of the arriving vertex toward
its attachment target; degrees count endpoint incidences, so a loop contributes two
(`EndpointMapMultigraph.degreeWithin`).

The laws satisfy: `P 0` is the single vertex with `m` loops; and for each step, if `s'`
extends `s` with new edges oriented out of the arriving vertex, then `P (t + 1) s'` is
`P t s` times the product over the `m` sequential attachments of
`(deg + self) / (2 * E + 1)`, where `deg` is the target's degree in the intermediate graph,
`self` is `1` when the target is the arriving vertex itself and `0` otherwise, and `E` is
the number of edges already present; snapshots that extend no predecessor, or whose new
edges are misoriented, have probability `0`.

Definition item 1 (`m = 1` base process): with `m = 1`, `P 0` is one vertex with a single
self-loop, and with `t = s - 2` the single factor of `paWeight` has denominator `2 * s - 1`,
numerator `d(vᵢ)` for an old target `vᵢ` and `0 + 1` for the arriving vertex `Fin.last _`
(whose intermediate degree is `0` before its edge is added).

## Expansion

Statement prerequisites:

None. The discrete-time Markov graph process is defined explicitly by the transition probabilities above.

## Sources

- B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free random graph process*, [§2, Eq. (1) and the following paragraph, p. 3](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10), for the sequential degree-proportional rule, the outward half-edge and the starting vertex with loops.
- R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press, 2017, [§8.2, Eq. (8.2.1)](https://doi.org/10.1017/9781316779422), the case $\delta=0$.
- A.-L. Barabási and R. Albert, [*Emergence of scaling in random networks*](https://doi.org/10.1126/science.286.5439.509), *Science* 286 (1999), 509–512, for the informal preferential-attachment model; the precise formulation above is not stated there.
