# Non-global Parikh tree automata

A non-global Parikh tree automaton copies its counters at a branch. Each child adds its own increment, and each leaf tests its own vector against the same semilinear set. With three counters, branching can both simulate a machine instruction and check that it was enabled. This makes asking whether **any** finite tree is accepted different from testing one given tree for membership.

## The model and the decision problem

- [Non-global Parikh tree automata and their languages](pathwise-parikh-tree-automata.md)
- [Nonemptiness is undecidable in every fixed dimension at least three](undecidable-nonemptiness.md)

The natural numbers in an automaton's finite transition and constraint tables may be written in binary. The reduction uses no resets. Herrmann and Osterholzer also study automata with resets, in which a child can start over at the zero vector. Their Theorem 4 proves decidability of membership for a given finite tree, even with resets. Their Theorem 3 concerns decidability of nonemptiness for the *linear* restriction, where at most one child of a rule receives the parent's counters and all other children reset. Neither result is a premise of the undecidability proof.

## The reduction from two counters

- [Two-counter machines with designated final states](two-counter-machine-acceptance.md)
- [Reaching a final state with zero counters from given counter values is undecidable](given-counters-zero-final-reachability.md)
- [Zero-to-zero acceptance of two-counter machines is undecidable](zero-to-zero-acceptance-is-undecidable.md)
- [The three-counter tree automaton of a two-counter machine](three-counter-simulation-automaton.md)
- [The decrement checker recognizes a nonnegative counter difference](decrement-checker.md)
- [The zero-test checker recognizes equality with the offset](zero-test-checker.md)
- [A common unit shift preserves one-hole simulation computations](diagonal-shift-of-a-simulation.md)
- [A two-counter machine accepts exactly when its simulation generates a tree](simulation-acceptance-equivalence.md)
- [Passing from three counters to a larger fixed dimension](larger-fixed-dimensions.md)

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, *EPTCS* 407 (2024), pp. 100–117; [arXiv:2409.06973v1](https://arxiv.org/abs/2409.06973v1). See §§4–4.1 for the models and §6, Lemma 9 and Theorems 2–4, for the decision problems.
