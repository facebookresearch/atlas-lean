# Same-level strict opening from a zero final coordinate

At a positive level $r$, let
$a_0>b_0>a_1>\cdots>b_{r-1}>a_r=0$ be interlacing real arrays. There is an outer array
$A=(A_0,\ldots,A_r)$ with $A_r>0$ such that $(A,b)$ still interlaces, its spectral objective
is strictly larger, and its entropy objective is strictly smaller:

$$
\Gamma(a,b)\lt \Gamma(A,b),\qquad \Phi(A,b)\lt \Phi(a,b).
$$

Claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), `MetricCodes.lean` L38134–L38156; Chapter 2 of *Ten Advances in Mathematics and Theoretical Computer Science* states it as Proposition 7.3(1) (p. 61). Proposition 7.3(1) permits both arrays to change, and its proof contracts both; this statement keeps the stabilizer array $b$ fixed, so it is stronger. The source is a preprint.

## Sources

- [Pinned formal statement](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L38134-L38156)
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Proposition 7.3(1), p. 61.
