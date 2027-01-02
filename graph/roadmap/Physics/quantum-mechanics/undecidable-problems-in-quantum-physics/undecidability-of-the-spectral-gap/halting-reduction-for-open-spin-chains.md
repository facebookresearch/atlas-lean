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
- [Halting of a code on an input](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)
- [Translation-invariant nearest-neighbor lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md)
- [Chain Hamiltonian](chain-hamiltonian.md)
- [Ground Energy](ground-energy.md)
- [Spectral Gap](spectral-gap.md)
- [Gapped and gapless families of lattice Hamiltonians](gapped-and-gapless-families-of-hamiltonians.md)
- [Is Classical](is-classical.md)

## Proof depends on

- [A constant energy shift from repeated local terms](open-chain-identity-shift.md)
- [Ground energy dichotomy for a computing chain](halting-and-computation-energy.md)
- [Separating the nonhalting spectrum from zero](shifted-computation-energies.md)
- [Dense auxiliary spectrum above zero](asymptotically-dense-auxiliary-chain.md)
- [A diagonal reference chain with unit gap](trivial-gapped-qubit-chain.md)
- [Guarded direct sum at each site of a chain](guarded-sum-of-two-chains.md)
- [Guard penalty at a change of sector](cost-of-a-sector-change.md)
- [Spectra on the two uniform sectors](uniform-sectors-of-the-spectral-gap-chain.md)

## Expansion

Check a common rational scaling of the unshifted computing and dense terms by a positive multiple of $\beta$, with active bonds of norm at most one. Verify the two input phases and both local norm bounds. Transfer the constant offset to the reference branch: check that subtracting the identity per reference site and adding it per reference bond makes the minimum $-1$ on each reference run, including a singleton. Compare this convention with the shifted uniform sectors.

For $k\ge1$ active runs and $l$ reference runs, establish the net charge $k-1$ from walls and reference minima. Compare the nonhalting sectors with the simple all-reference ground state. For halting, bound the cost of joining the active runs by $k-1$ while retaining all reference sites at one end. Establish that a minimizing sector can be taken with one active interval whose length tends to infinity. Transfer the dense levels on this interval relative to the actual minimum, not a fixed zero of energy.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §§I–II, (1) and Theorem 1, pp. 2–3, and §VII, Lemmas 23–24 and Theorems 25–26, p. 19. The comparison of run energies remains to be established separately.
