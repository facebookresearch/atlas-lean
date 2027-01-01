# Ground energy dichotomy for a computing chain

For a Turing machine $M$ and a natural input $n$, one can effectively construct a translation-invariant open nearest-neighbor chain $C_N(M,n)$ of fixed finite local dimension with local terms independent of the positive length $N$. Write $E_N$ for its ground energy.

- If $M(n)$ does not halt, $E_N\ge0$ at every length.
- If $M(n)$ halts, $E_N\to-\infty$ as $N\to\infty$, with bounded energy per site.

## Depends on

- [Halting of a code on an input](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)
- [Translation-invariant nearest-neighbor lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md)
- [Chain Hamiltonian](chain-hamiltonian.md)
- [Ground Energy](ground-energy.md)

## Proof depends on

- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Local penalties for an unfinished computation](failed-computation-penalties.md)
- [Marker Hamiltonian with a prescribed path evolution](variable-length-marker-hamiltonian.md)
- [Initializing a machine history inside a marked segment](segment-history-initialization.md)
- [Sign of the energy on one marked tape](energy-sign-on-one-tape.md)
- [Additivity of the computation energy over legal segments](ground-energy-of-marked-intervals.md)

## Expansion

For nonhalting inputs establish the missing truncation estimate in the single-tape step before adding segment energies. Prove a lower bound of zero in every signature, not just the legal paths. Include the unmarked sector and the sectors where the marker block is at least $1/2$ before multiplication by $\mu(n)$, with nonnegative initialization and failure terms. For missing endpoint markers, adjacent markers, illegal paths, undersized tapes and forbidden parity, bound the remaining bonuses after the local charges. A relative improvement of a signature is not by itself an absolute lower bound.

If $w_0$ is the least admissible interior width, check $E_N\ge0$ separately for $1\le N<w_0+2$ in the nonhalting case, including the on-site matrix at $N=1$ and the two-site matrix sum at $N=2$. For halting, use a successful width $w$ and bound the energy above by $\lfloor(N-1)/(w+1)\rfloor\nu(w)+O(1)$, with $\nu(w)<0$ the single-segment energy. Account for the shared marker and bound the end cost independently of $N$. A linear lower bound from the local norms suffices in this case.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §IV.E, Theorems 10–11, p. 12, §VI, Lemma 18, p. 16, Theorem 22 and its proof, pp. 18–19, including the conclusion immediately before §VII.
