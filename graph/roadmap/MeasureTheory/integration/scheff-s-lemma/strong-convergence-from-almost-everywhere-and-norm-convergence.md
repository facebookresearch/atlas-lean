# Strong convergence from almost-everywhere convergence and convergence of the norms

Fix $1\le p<\infty$. Let $A\subseteq\mathbb R^n$ be measurable for an outer measure $\mu$, using its associated measure on measurable sets. Let $f_1,f_2,\ldots$ and $f$ be real functions in $L^p(A,\mu)$. Suppose that $f_i(x)\to f(x)$ for $\mu$-almost every $x\in A$ and that $\|f_i\|_{L^p(A,\mu)}\to\|f\|_{L^p(A,\mu)}$. Then

$$
 \lim_{i\to\infty}\int_A |f_i-f|^p\,d\mu=0,
$$

so $f_i\to f$ in the $L^p$ norm. The hypotheses concern the norms of the functions, not an integrable bound on the whole sequence. They impose no finiteness condition on $\mu(A)$.

## Depends on

- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)
- [Carathéodory measurable set](../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md)

## Proof depends on

- [Fatou's lemma](../nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): apply the lemma to $2^p(|f_i|^p+|f|^p)-|f_i-f|^p$, which is nonnegative by the scalar power inequality and tends almost everywhere to $2^{p+1}|f|^p$. Convergence of the norms then leaves a nonpositive upper limit for the nonnegative error integrals.

## Related topics

- [Scheffé's lemma](scheffe-lemma.md): the endpoint for real functions on an arbitrary measure space.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.4, Theorem 1.38 and its proof, p. 20](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=23); [§1.1, Definition 1.1, p. 1](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=4) (measure convention).
