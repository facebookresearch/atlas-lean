# Closest-vector gap hardness for finite rational p-norms, as a statement

This is the statement that, for each fixed rational $p\ge1$, the closest vector problem in the $\ell_p$ norm is NP-hard to approximate within the factor $n^{1/(200p)}$, where $n$ is the lattice rank: precisely, that the following promise problem is NP-hard under deterministic polynomial-time reductions. An input has dimension $n>0$, a nonsingular integer basis matrix $B$, a rational target $a\in\mathbb Q^n$ and a positive rational radius $r$. With $\|x\|_p=(\sum_i|x_i|^p)^{1/p}$, the yes promise is $\|Bz-a\|_p\le r$ for some $z\in\mathbb Z^n$, and the no promise is $\|Bz-a\|_p>n^{1/(200p)}r$ for every $z\in\mathbb Z^n$.

Arora, Babai, Stern and Sweedyk (1997) proved, for the nearest lattice vector problem in any $\ell_p$ norm, that approximation within any constant factor is NP-hard, and that a polynomial-time approximation within $2^{\log^{0.5-\varepsilon} n}$, for some $\varepsilon>0$, would put every NP language in deterministic quasi-polynomial time. OpenAI claims the statement above in its unrefereed preprint *Ten Advances in Mathematics and Theoretical Computer Science* (version of 6 August 2026), Chapter 7, Corollary 16 (p. 214).

Claimed statement: `GapCVP.Comparator.finitePNormGapCVPIsNPHard` in `openai/ten-proofs` at commit 94bc0feb (not read; unverified) states this, for each rational $p\ge1$, for the promise problem `finitePGapCVPPromise`, with the norm evaluated over the reals and no integrality requirement on the target; it does not cover $p=\infty$.

## Depends on

- [Binary promise reductions for lattice and decoding problems](promise-reductions-for-lattices-and-linear-codes.md)

## Proof depends on

- [Binary nearest-codeword gap hardness, as a statement](binary-nearest-codeword-gap-hardness.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, unrefereed preprint, version of 6 August 2026, Chapter 7, Corollary 16, p. 214 (not read; unverified), <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>.
- `openai/ten-proofs` at commit 94bc0feb, [`ComparatorChallenges/H_GapCVP.lean`, lines 307–308](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/H_GapCVP.lean#L307-L308): the claimed formal statement `GapCVP.Comparator.finitePNormGapCVPIsNPHard` (not read; unverified).
- S. Arora, L. Babai, J. Stern and Z. Sweedyk, "The hardness of approximate optima in lattices, codes, and systems of linear equations", J. Comput. System Sci. 54 (1997), abstract, <https://doi.org/10.1006/jcss.1997.1472>.
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
