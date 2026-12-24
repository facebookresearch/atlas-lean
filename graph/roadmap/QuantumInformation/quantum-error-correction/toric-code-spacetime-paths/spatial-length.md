# Spatial length of a nontrivial spacetime path

Let $L \ge 2$ and $T \ge 0$ be integers. In the [decoding slab](../topological-codes/minimum-weight-decoding-of-the-toric-code.md)
of the $L \times L$ toric code with $T$ noisy rounds and one perfect final round, let $\gamma$ be a self-avoiding
closed path. Its edges are distinct, including any parallel edges when $L=2$, and only the initial and final
vertices coincide.

Suppose that the projection of $\gamma$ onto the dual torus, counting its space-like edges modulo two across
the time slices, is not the boundary modulo two of a set of dual faces. Then $\gamma$ contains at least $L$
space-like edges, irrespective of the number of time-like edges.

## Expansion

The projection of a closed spacetime path must be a cycle of the dual lattice, with at most as many edges in
its support as the path has space-like edges.

## Depends on

- [Toric code](../topological-codes/toric-code.md)
- [Minimum-weight decoding of the toric code](../topological-codes/minimum-weight-decoding-of-the-toric-code.md)
- [Indexed walk](../../../GraphTheory/paths-cycles-connectivity/eulerian-circuits/indexed-walk.md)

## Proof depends on

- [Homologically nontrivial cycles on the $L \times L$ torus have length at least $L$](../topological-codes/homologically-nontrivial-cycles-on-the-torus-have-length-at-least-l.md): the dual lattice case.

## Sources

- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002), 4452–4505, arXiv:quant-ph/0110143v1, §V.B, p. 20 (the lower bound on the number of space-like edges, stated without proof).
