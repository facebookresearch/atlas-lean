# Tail integrals of a nonincreasing regularly varying function of index $-\alpha$ with $\alpha>m+1$

Let $S:[0,\infty)\to[0,\infty)$ be nonincreasing with $S(u)>0$ for all sufficiently large $u$, and suppose that for some $\alpha>0$

$$\frac{S(hu)}{S(u)}\to h^{-\alpha}\qquad(u\to\infty)\quad\text{for every }h>0.$$

Let $m$ be real with $m+1<\alpha$. Then $\int_a^\infty u^mS(u)\,du$ is finite for every $a>0$, and

$$\int_a^\infty u^mS(u)\,du\ \sim\ \frac{a^{m+1}S(a)}{\alpha-m-1}\qquad(a\to\infty).$$

In particular this holds for $m=0$ and $m=1$ when $\alpha>2$.

## Depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md): the hypothesis is the ratio form of regular variation of index $-\alpha$.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $t\mapsto at$ on $(1,\infty)$, determinant $a$.
- [Measurability of nondecreasing functions](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/monotone-measurable.md): applied to $-S$, so $S$ is Borel measurable.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): with the integrable majorant $2^{\alpha-\varepsilon}t^{m-\alpha+\varepsilon}$ on $[1,\infty)$.
- The dyadic majorant: for $0<\varepsilon<\min(\alpha,\alpha-m-1)$ there is $u_0$ with $S(at)\le2^{\alpha-\varepsilon}t^{-\alpha+\varepsilon}S(a)$ for $a\ge u_0$ and $t\ge1$ (plain text).

## Related topics

- [Ratio limit of a regularly varying function](../regular-variation/ratio-tendsto.md): gives the ratio hypothesis for a regularly varying $S$.
- [Karamata's integral theorem](../regular-variation/karamata-integral.md): the lower integrals $\int_0^x$, when the exponent sum is positive.
- [Potter's bound](../regular-variation/potter-upper.md): the corresponding bound for $u\in(0,1]$.

## Expansion

- Formalize Karamata's theorem for tail integrals of a nonincreasing regularly varying function.

## Sources

- The result is derived here.
