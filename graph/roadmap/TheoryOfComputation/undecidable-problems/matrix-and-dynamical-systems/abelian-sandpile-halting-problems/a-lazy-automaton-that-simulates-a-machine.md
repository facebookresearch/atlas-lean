# A lazy automaton that simulates a Turing machine

A lazy automaton can run a Turing machine while initialising only one blank square per step on each side, and stop when the machine halts.

**Theorem.** For every Turing machine there is a [lazy cellular automaton](lazy-cellular-automata.md) that simulates it and that halts if and only if the machine halts.

The head of a Turing machine moves at speed one, so initialising one blank square per time step in each direction keeps the simulation supplied. Two wavefronts carry that initialisation outwards at speed one; when the simulated machine enters a final state, a lazy state appears and spreads at speed two, overtakes both wavefronts and stops them, leaving every square lazy after finitely many steps. If the machine never halts, the wavefronts advance forever and the automaton does not halt.

## Depends on

- [Lazy cellular automata](lazy-cellular-automata.md)

## Proof depends on

None.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2 ([arXiv](https://arxiv.org/abs/1508.00161v2)), whose numbering is used and whose published numbering and text were not checked: Section 6, which constructs the automaton, and the paragraph introducing it at the end of Section 5.
