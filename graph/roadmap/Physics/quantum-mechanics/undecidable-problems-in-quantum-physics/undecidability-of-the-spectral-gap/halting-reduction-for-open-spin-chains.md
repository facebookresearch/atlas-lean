# Halting gives a gapless open spin chain

Fix a universal Turing machine $U$. There is a fixed local dimension $d\ge2$ for which, for any rational $0<\beta\le1$, one can explicitly construct coefficient matrices of the two-phase form. For every natural input $n$ the operator norms satisfy $\|h_1(n)\|\le2$ and $\|h_2(n)\|\le1$. On $(\mathbb C^d)^{\otimes N}$ with open ends take

$$
H_N(n)=\sum_{j=1}^N h_1(n)_j+\sum_{j=1}^{N-1} h_2(n)_{j,j+1},\qquad N\ge1.
$$

- If $U(n)$ halts, the family is gapless: for some $c>0$ and every $\varepsilon>0$, at all sufficiently large lengths every point between the ground energy $E_N$ and $E_N+c$ lies within $\varepsilon$ of an eigenvalue.
- If $U(n)$ never halts, the ground energy is simple and the gap is at least $1$ for **every** positive length.

The perturbations of the classical diagonal interactions can be made arbitrarily small in local operator norm.

## Depends on

- [Two phases in the local matrices of the chain gap problem](interactions-for-the-chain-gap-problem.md)
- [Halting of a code on an input](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md)
- [Translation-invariant nearest-neighbor lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md)
- [Chain Hamiltonian](chain-hamiltonian.md)
- [Ground Energy](ground-energy.md)
- [Spectral Gap](spectral-gap.md)
- [Gapped and gapless families of lattice Hamiltonians](gapped-and-gapless-families-of-hamiltonians.md)
- [Is Classical](is-classical.md)

## Proof depends on

- [Ground energy dichotomy for a computing chain](halting-and-computation-energy.md)
- [Separating the nonhalting spectrum from zero](shifted-computation-energies.md)
- [Dense auxiliary spectrum above zero](asymptotically-dense-auxiliary-chain.md)
- [A diagonal reference chain with unit gap](trivial-gapped-qubit-chain.md)
- [Guarded direct sum at each site of a chain](guarded-sum-of-two-chains.md)
- [Guard penalty at a change of sector](cost-of-a-sector-change.md)
- [Spectra on the two uniform sectors](uniform-sectors-of-the-spectral-gap-chain.md)

## Expansion

Assemble the local terms of the computation and the dense auxiliary chain, with a separate classical sector. Check the norm bounds and the constant energy offset together, including at length one. Compare the lowest energies across sectors and track the dense levels relative to the actual ground energy. Separate the two input phases from the fixed coefficient matrices.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §§I–II, (1) and Theorem 1, pp. 2–3, and §VII, Theorem 26, p. 19.
