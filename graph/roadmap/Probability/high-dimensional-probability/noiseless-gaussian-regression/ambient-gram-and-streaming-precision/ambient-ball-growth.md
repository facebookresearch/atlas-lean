# Ambient closed-ball growth of a finite measure

Let $d\ge1$ be an integer, $H>0$, and $\beta\in\mathbb R$. A finite Borel measure $\mu$ on Euclidean $\mathbb R^d$ has ambient closed-ball growth with coefficient $H$ and exponent $\beta$ if

$$
\mu(\overline B(x,r))\le Hr^\beta\qquad(x\in\mathbb R^d,\ r>0).
$$

The centres need not lie in the support of $\mu$. The condition itself imposes no support ball or probability normalization. A prescribed support ball, when needed, has its own centre and radius.

## Depends on

None.

## Sources

- [Fixed-release `AmbientBallBound`, lines 27–29](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L27-L29), restricted here to a positive coefficient and finite Borel measures.
- [*Memory and precision in noiseless Gaussian regression*, Theorem 3.1, p. 7, (9)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=7) (accompanying preprint, 27 September 2026), for the use with a separate support ball.
