# Strong convergence from almost-everywhere convergence and convergence of the norms

Fix $1\le p<\infty$. Let $A\subseteq\mathbb R^n$ be measurable for an outer measure $\mu$, using its associated measure on measurable sets. Let $f_1,f_2,\ldots,f$ belong to the real $L^p(A,\mu)$ space. Choose measurable representatives finite off a common null set; values on that null set do not affect the conclusions. Suppose that $f_i(x)\to f(x)$ for $\mu$-almost every $x\in A$ and that $\|f_i\|_{L^p(A,\mu)}\to\|f\|_{L^p(A,\mu)}$. Then

$$
 \lim_{i\to\infty}\int_A |f_i-f|^p\,d\mu=0,
$$

so $f_i\to f$ in the $L^p$ norm. The hypotheses concern the norms of the functions, not an integrable bound on the whole sequence. They impose no finiteness condition on $\mu(A)$.

## Depends on

- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md)

## Proof depends on

- [Fatou's lemma](../../nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): put $M_i=\int_A|f_i|^p\,d\mu$, $M=\int_A|f|^p\,d\mu$, and $E_i=\int_A|f_i-f|^p\,d\mu$. The triangle inequality and $(a+b)^p\le(2\max(a,b))^p\le 2^p(a^p+b^p)$ give $0\le E_i\le 2^p(M_i+M)$. Apply Fatou to $2^p(|f_i|^p+|f|^p)-|f_i-f|^p$, which tends almost everywhere to $2^{p+1}|f|^p$. Since $M_i=\|f_i\|_p^p\to M<\infty$, Fatou yields $2^{p+1}M\le 2^{p+1}M-\limsup_i E_i$. Thus $E_i\to0$.

## Related topics

- [Scheffé's lemma](scheffe-lemma.md): the endpoint for real functions on an arbitrary measure space.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.4, Theorem 1.38 and its proof, p. 20](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=23); [§1.1, Definition 1.1, p. 1](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=4) (measure convention). The scalar power bound used in this proof is [inequality (1.10), p. 6](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=9).
