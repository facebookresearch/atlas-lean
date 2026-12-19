# Undecidability of the spectral gap for open spin chains

For some fixed local dimension $d\ge2$ and any fixed rational $0<\beta\le1$, there is no algorithm for the following promise problem. The input gives the finite two-phase description of translation-invariant on-site and nearest-neighbor matrices of norms at most $2$ and $1$, respectively. The open chains of positive length are promised to satisfy one of these alternatives:

- Every length has a simple ground energy with spectral gap at least $1$.
- The spectrum becomes dense on an interval of fixed positive width above the ground energy as the length grows.

The task is to decide which alternative holds. Undecidability already holds with the coefficient matrices fixed as in the halting reduction and only the integer $n$ varying.

## Depends on

- [Two phases in the local matrices of the chain gap problem](interactions-for-the-chain-gap-problem.md)
- [Halting gives a gapless open spin chain](halting-reduction-for-open-spin-chains.md)
- [Gapped and gapless families of lattice Hamiltonians](gapped-and-gapless-families-of-hamiltonians.md)
- [Spectral Gap](spectral-gap.md)
- [Chain Hamiltonian](chain-hamiltonian.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of a code on an input](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Repair the truncated-readout estimate before deducing the nonhalting gap. In Bausch et al., arXiv:1810.01858v2, the last estimate in the proof of Lemma 15(2) loses a square when passing to the probe probability. For the all-ones input $\eta=2^m-1$ of bit length $|\eta|=m$ and fixed admissible even precision $k<2m$, the probability in (10) is $\sin^2(\pi 2^{k-2m})=o(\mu)$ as $m\to\infty$, where $\mu=2^{-2|\eta|}$. Thus the proof of Theorem 1 in that version does not establish the positive-energy branch of Theorem 20 for this case. Obtain a sufficient uniform penalty bound or repair the encoding and verify the two-phase form before applying the halting reduction.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §II, Theorem 1 and discussion, pp. 2–3, and §VII, Theorem 26, p. 19; (10) and Lemma 15(2), p. 14, Lemma 18 and Theorem 20, p. 16, for the step requiring repair.
