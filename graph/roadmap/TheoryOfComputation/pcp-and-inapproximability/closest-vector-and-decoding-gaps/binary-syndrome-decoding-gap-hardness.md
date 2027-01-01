# Binary syndrome decoding gap hardness, as a statement

This is the statement that binary syndrome decoding is NP-hard to approximate within the factor $n^{1/200}$, where $n$ is the block length: precisely, that the following promise problem is NP-hard under deterministic polynomial-time reductions. An input consists of a block length $n>0$, a binary parity-check matrix $H$ with $n$ columns, a binary syndrome $s$ with one coordinate per row of $H$ and an integer radius $r>0$. In a yes instance there is $z\in\mathbb F_2^n$ with $Hz=s$ and $\operatorname{wt}(z)\le r$. In a no instance there is at least one $z$ with $Hz=s$, and every such $z$ has $\operatorname{wt}(z)>n^{1/200}r$.

Syndrome decoding is the parity-check form of the nearest codeword problem. Arora, Babai, Stern and Sweedyk (1997) proved that approximating the nearest codeword problem for binary codes within any constant factor is NP-hard, and that a polynomial-time approximation within $2^{\log^{0.5-\varepsilon} n}$, for some $\varepsilon>0$, would put every NP language in deterministic quasi-polynomial time. OpenAI claims the statement above in its unrefereed preprint *Ten Advances in Mathematics and Theoretical Computer Science* (version of 6 August 2026), Chapter 7, Corollary 15 (p. 214).

Claimed statement: `GapCVP.Comparator.binarySyndromeDecodingIsNPHard` in `openai/ten-proofs` at commit 94bc0feb (not read; unverified) states this for the promise problem `binarySyndromeDecodingPromise`, in which an inconsistent syndrome is outside both promises.

## Depends on

- [Binary promise reductions for lattice and decoding problems](promise-reductions-for-lattices-and-linear-codes.md)

## Proof depends on

- [Binary nearest-codeword gap hardness, as a statement](binary-nearest-codeword-gap-hardness.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, unrefereed preprint, version of 6 August 2026, Chapter 7, Corollary 15, p. 214 (not read; unverified), <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>.
- `openai/ten-proofs` at commit 94bc0feb, [`ComparatorChallenges/H_GapCVP.lean`, lines 268–269](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/H_GapCVP.lean#L268-L269): the claimed formal statement `GapCVP.Comparator.binarySyndromeDecodingIsNPHard` (not read; unverified).
- S. Arora, L. Babai, J. Stern and Z. Sweedyk, "The hardness of approximate optima in lattices, codes, and systems of linear equations", J. Comput. System Sci. 54 (1997), abstract, <https://doi.org/10.1006/jcss.1997.1472>.
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
