# Logarithmic coefficients for multicolor triangle Ramsey numbers, as a statement

This is the statement that for every real $\varepsilon>0$ and every sufficiently large integer $k$,

$$ (1/3-\varepsilon)k\log k\le \log R_k(3)\le (1+\varepsilon)k\log k.$$

Both inequalities hold beyond a common cutoff that may depend on $\varepsilon$; all logarithms are natural. This bounds the normalized coefficients from below and above, not their convergence to a single value. OpenAI's unrefereed Ten Advances (2026) claims $k^{(1/3-o(1))k}\le R_k(3)\le k^{(1+o(1))k}$, whose lower side is the lower side here.

Erdős Problem 183 asks for $\lim_{k\to\infty}R(3;k)^{1/k}$. Radziszowski's dynamic survey *Small Ramsey Numbers* (revision #18, 24 April 2026) gives $R_r(3)\ge(3.28\ldots)^r$ as the best known lower bound and states that the limit exists, "though it can be infinite" (§6.2(c),(e)); the problem's record on the Erdős Problems site states that the limit is infinite, "proved by an internal model at OpenAI" (record read 9 December 2026).

## Depends on

- [Multicolor triangle Ramsey number](multicolor-triangle-ramsey-number.md)

## Proof depends on

- [Explicit lower bound for the multicolor triangle Ramsey number, as a statement](multicolor-triangle-ramsey-number-explic.md)
- [Finite Ramsey theorem for pairs](../../../Combinatorics/ramsey-theory/structural-ramsey/ramsey-two-uniform.md)

## Sources

- [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf) (not read; unverified), an unrefereed preprint
- S. P. Radziszowski, [*Small Ramsey Numbers*](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf), *Electronic Journal of Combinatorics*, Dynamic Survey DS1.18 (revision #18, 24 April 2026), §6.2(c),(e).
- [Erdős Problem 183](https://www.erdosproblems.com/183), read 9 December 2026.
- [Claimed statement: `triangleRamseyNumber_log_sharp_coefficients`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/I_MulticolorTriangleRamsey.lean)
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
