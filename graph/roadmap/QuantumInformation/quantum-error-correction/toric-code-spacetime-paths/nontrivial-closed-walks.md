# Self-avoiding paths in nontrivial closed walks

Let $L \ge 2$ and $T \ge 0$ be integers. In the [toric-code decoding slab](../topological-codes/minimum-weight-decoding-of-the-toric-code.md),
vertices are pairs of a dual lattice site on the $L \times L$ torus and a time in $1,\ldots,T+1$.
Space-like edges are dual lattice edges at times $1,\ldots,T$; time-like edges join successive times at one site.
A walk records the edge traversed at each step, distinguishing parallel edges when $L=2$.

The spatial projection of a closed walk counts traversals of each dual lattice edge modulo two over all times,
ignoring time-like steps. Call the walk *spatially nontrivial* if this projection is not the boundary modulo two
of a set of dual faces. A self-avoiding closed path uses distinct edges and repeats no vertex except for the
return to its starting vertex.

Every spatially nontrivial closed walk contains a spatially nontrivial self-avoiding closed path: one can delete
some steps, possibly none, and retain such a closed path in the original cyclic order.

## Expansion

The prerequisites include additivity of the spatial homology class under concatenation of closed walks.

## Depends on

- [Toric code](../topological-codes/toric-code.md)
- [Minimum-weight decoding of the toric code](../topological-codes/minimum-weight-decoding-of-the-toric-code.md)
- [Indexed walk](../../../GraphTheory/paths-cycles-connectivity/eulerian-circuits/indexed-walk.md)

## Related topics

- [Minimum-weight decoding fails only on a homologically nontrivial cycle](../topological-codes/minimum-weight-decoding-fails-only-on-a-nontrivial-cycle.md): the perfect-syndrome case.

## Sources

- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002), 4452–4505, arXiv:quant-ph/0110143v1, §V.B, p. 19 (the closed-walk assertion, stated without proof).
