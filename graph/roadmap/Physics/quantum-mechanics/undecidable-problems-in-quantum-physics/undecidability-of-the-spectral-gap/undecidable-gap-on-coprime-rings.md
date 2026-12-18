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
- [Halting of a code on an input](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md)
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
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Account for the marker charges when every interval closes on a ring. Replace the open-end energy offset by cyclic labels in the computing branch. Check the contribution of a defect, the bounds for nonuniform sectors and the dense-spectrum limit along the permitted lengths.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §VIII.A, Lemma 27 and proof, pp. 19–20, with Theorem 1, pp. 2–3.
