# Reset-net coverability reduces to weak nested data class memory automaton emptiness

For every coverability instance consisting of a Petri net with reset arcs, an initial marking $M_0$ and a target
marking $M$, one can construct a level-$2$ weak [nested data class memory automaton](nested-data-class-memory-automata.md)
whose language is nonempty exactly when the net has a reachable marking $M'$ with $M'\ge M$ pointwise.

As in the reachability reduction, level-$1$ data values represent places, their level-$2$ children represent tokens,
and a reset abandons a place value and its children before choosing a fresh place value. Weakness removes the local
acceptance condition, so tokens beyond those required by the target do not prevent acceptance.

## Depends on

- [Nested data class memory automata](nested-data-class-memory-automata.md)
- [Reachability for Petri nets with two reset, transfer or doubling arcs is undecidable](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/decision-problems-for-nets-and-vass/extended-nets-and-affine-vass/reachability-with-two-reset-or-transfer-arcs.md)

## Proof depends on

- [Class memory automata](class-memory-automata.md)

## Expansion

The source states this qualitative reduction and sketches its place-bag, token-child and reset construction, but does
not give an explicit bound on the construction's running time or output size. To use it for an Ackermann-hardness
transfer, a complete expansion must give or cite a primitive-recursive bound (for example, a polynomial-time bound).
Until then this page remains not ready.

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14). Read in arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)), Example 2 (coverability and weak class memory automata) and Example 8 (reset arcs and the weak level-$2$ nested encoding).
