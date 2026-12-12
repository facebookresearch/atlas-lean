# Reset-net reachability reduces to nested data class memory automaton emptiness

For every reachability instance consisting of a Petri net with reset arcs, an initial marking and a target marking,
one can construct a level-$2$ [nested data class memory automaton](nested-data-class-memory-automata.md) whose
language is nonempty exactly when the target marking is reachable.

The construction represents each place by a level-$1$ data value and each token in that place by a level-$2$ child.
A reset moves the place's current level-$1$ value to a dead state, after which neither it nor its children are used
again, and selects a fresh level-$1$ value for later tokens. The local acceptance condition rules out tokens left
outside the target marking.

## Depends on

- [Nested data class memory automata](nested-data-class-memory-automata.md)
- [Reachability for Petri nets with two reset, transfer or doubling arcs is undecidable](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/decision-problems-for-nets-and-vass/extended-nets-and-affine-vass/reachability-with-two-reset-or-transfer-arcs.md)

## Proof depends on

- [Class memory automata](class-memory-automata.md)

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14). Read in arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)), Example 2 (the token encoding for class memory automata) and Example 8 (reset arcs and the level-$2$ nested encoding).
