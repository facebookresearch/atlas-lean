# Ambient closed-ball growth of a measure

Let $d$ be a natural number and $H,\beta$ real numbers. A Borel measure $\mu$ on Euclidean $\mathbb R^d$ has ambient closed-ball growth with coefficient $H$ and exponent $\beta$ if

$$
\mu(\overline B(x,r))\le\max\{0,Hr^\beta\}
\qquad(x\in\mathbb R^d,\ r>0),
$$

where the right side is embedded in the extended nonnegative reals. The centers need not lie in the support of $\mu$. The definition itself imposes no finiteness, support ball, sign condition on $H$, or probability normalization. A prescribed support ball, when needed, has its own center and radius.

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

None. This page defines a condition.

## Sources

- [`OAI.MemoryPrecision.AmbientBallBound`, `AmbientGram.lean`, lines 27–29](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/MemoryPrecision/AmbientGram.lean#L27-L29).
- [*Memory and precision in noiseless Gaussian regression*, Theorem 3.1, p. 7, (9)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=7) (accompanying preprint, 27 September 2026), for the use with a separate support ball and positive coefficient.
