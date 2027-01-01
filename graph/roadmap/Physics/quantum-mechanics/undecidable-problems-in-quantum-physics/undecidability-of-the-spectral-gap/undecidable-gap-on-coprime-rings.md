# Spectral gap undecidability on rings of coprime length

Fix an integer $P\ge2$. Consider the periodic version of the two-phase chain problem with lengths $N\ge2$ coprime to $P$. The local dimension may grow with $P$ but is fixed independently of the input and length. For any rational $0<\beta\le1$ the local matrices can be chosen effectively as in the open-chain reduction, with on-site norm at most $2$ and bond norm at most $1$. The energy operator is

$$
H_N(n)=\sum_{j=1}^N \big(h_1(n)_j+h_2(n)_{j,j+1}\big),
$$

where site indices are taken modulo $N$, so that the bond term $h_2(n)_{N,N+1}$ acts on sites $N$ and $1$.

For a fixed universal machine, halting on $n$ gives a gapless family, while nonhalting gives a simple ground energy and gap at least $1$ at every allowed length. Density in the gapless case is measured along the allowed lengths. Deciding the two promised alternatives remains impossible.

## Depends on

- [Two phases in the local matrices of the chain gap problem](interactions-for-the-chain-gap-problem.md)
- [Halting gives a gapless open spin chain](halting-reduction-for-open-spin-chains.md)
- [Gapped and gapless families of lattice Hamiltonians](gapped-and-gapless-families-of-hamiltonians.md)
- [Halting of a code on an input](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Spectral Gap](spectral-gap.md)
- [On Site](on-site.md)
- [On Bond](on-bond.md)

## Proof depends on

- [A forced defect in a cyclic labeling](cyclic-label-penalty.md)
- [Marker Hamiltonian with a prescribed path evolution](variable-length-marker-hamiltonian.md)
- [Ground energy dichotomy for a computing chain](halting-and-computation-energy.md)
- [Dense auxiliary spectrum above zero](asymptotically-dense-auxiliary-chain.md)
- [A diagonal reference chain with unit gap](trivial-gapped-qubit-chain.md)
- [Guarded direct sum at each site of a chain](guarded-sum-of-two-chains.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Check a construction in which a failed cyclic-label bond between active sites replaces the active interaction by a unit charge and cuts the interval. Keep the reference branch unshifted. Verify the local matrix bounds and the two-phase form. For an all-active labeling with $r$ defects, compare $r$ open pieces plus charge $r$ with one open piece plus a single defect. For $k$ active runs separated by reference runs and $j$ internal defects, check the charge $2k+j$ and the contributions of all $r=k+j$ active pieces. Include singleton pieces and the two directed bonds at length two.

Bound the cost of joining the pieces by $r-1$. Compare the result with the reference energy zero in the nonhalting case. In the halting case show that a minimizing sector can be chosen with one active interval whose length tends to infinity along the allowed lengths, and place dense levels above the true minimum. Counting defects alone does not compare the sector energies.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §VIII.A, Lemma 27 and proof, pp. 19–20, with Theorem 1, pp. 2–3. The cut-bond construction in the expansion is a separate approach to the energy comparison.
