# A lazy automaton halts exactly when its sandpile does

Implementing a lazy automaton as a fuse circuit, and that circuit as a sandpile, preserves halting in both directions.

**Lemma.** If there is no malfunction, the [lazy automaton](lazy-cellular-automata.md) halts if and only if finitely many *and* gates in the corresponding fuse circuit activate.

**Corollary.** If there is no malfunction, the lazy automaton halts, in the sense that all states are $\lambda$ at some finite time, if and only if the corresponding sandpile halts, in the sense that it eventually stabilises.

A square whose state is decided makes the wires of its cube and its neighbours topple, and nothing more distant, so a halting automaton leaves finitely many topplings in total and a non-halting one sets the state in infinitely many cubes.

## Depends on

- [Lazy cellular automata](lazy-cellular-automata.md)
- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

None.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2 ([arXiv](https://arxiv.org/abs/1508.00161v2)), whose numbering is used and whose published numbering and text were not checked: Lemma 4 and Corollary 1 of Section 5, with the paragraph before them.
