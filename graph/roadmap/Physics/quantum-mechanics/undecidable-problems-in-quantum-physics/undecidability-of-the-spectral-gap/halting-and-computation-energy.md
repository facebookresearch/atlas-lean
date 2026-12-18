# Ground energy dichotomy for a computing chain

For a Turing machine $M$ and a natural input $n$, one can effectively construct a translation-invariant open nearest-neighbor chain $C_N(M,n)$ of fixed finite local dimension with local terms independent of the positive length $N$. Write $E_N$ for its ground energy.

- If $M(n)$ does not halt, $E_N\ge0$ at every length.
- If $M(n)$ halts, $E_N\to-\infty$ as $N\to\infty$, with bounded energy per site.

## Depends on

- [Halting of a code on an input](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md)
- [Translation-invariant nearest-neighbor lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md)
- [Chain Hamiltonian](chain-hamiltonian.md)
- [Ground Energy](ground-energy.md)

## Proof depends on

- [Marker Hamiltonian with a prescribed path evolution](variable-length-marker-hamiltonian.md)
- [Initializing a machine history inside a marked segment](segment-history-initialization.md)
- [Sign of the energy on one marked tape](energy-sign-on-one-tape.md)
- [Additivity of the computation energy over legal segments](ground-energy-of-marked-intervals.md)

## Expansion

Bound the sectors outside the legal tape decomposition, including the shortest chains. In the halting case analyze repeated copies of a shortest successful tape and control the unmatched end of the chain. Keep track of the shared marker between successive copies.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §VI, Theorem 22 and its proof, pp. 18–19, including the conclusion immediately before §VII.
