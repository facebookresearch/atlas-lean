# Next-level strict refinement from a positive final coordinate

Let
$a_0>b_0>a_1>\cdots>b_{r-1}>a_r>0$ be interlacing real arrays at level $r$. There are
interlacing arrays $A_0>B_0>A_1>\cdots>B_r>A_{r+1}\ge 0$ at level $r+1$ whose spectral
objective is strictly larger and whose entropy objective is strictly smaller:

$$
\Gamma(a,b)\lt \Gamma(A,B),\qquad \Phi(A,B)\lt \Phi(a,b).
$$

Claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), `MetricCodes.lean` L37433–L37475; Chapter 2 of *Ten Advances in Mathematics and Theoretical Computer Science* states it as Proposition 7.3(2) (p. 61). Proposition 7.3(2) also pins the new terminal outer coordinate to zero; this statement does not, so it is weaker. The source is a preprint.

## Sources

- [Pinned formal statement](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L37433-L37475)
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Proposition 7.3(2), p. 61.
