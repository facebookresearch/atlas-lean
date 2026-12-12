# Marcinkiewicz-Zygmund inequality

For independent centred variables, the p-th absolute moment of their sum is comparable, with constants depending only on p, to the p-th moment of their square function.

**Theorem (Marcinkiewicz and Zygmund).** For every $p\ge1$ there are constants $A_p,B_p\in(0,\infty)$ such that for all $n\ge1$ and all independent real random variables $X_1,\dots,X_n$ with $EX_i=0$ and $E|X_i|^p<\infty$,

$$
A_p\,E\Big(\sum_{i=1}^nX_i^2\Big)^{p/2}\le E\Big|\sum_{i=1}^nX_i\Big|^p\le B_p\,E\Big(\sum_{i=1}^nX_i^2\Big)^{p/2}.
$$

These are the discrete analogues for independent sums of the Burkholder square-function inequalities, which extend them to $p>1$ for martingales.

## Expansion

Symmetrization with an independent copy reduces the claim to symmetric variables up to constant factors; conditioning on the $X_i$ and multiplying by independent Rademacher signs turns $E|\sum\varepsilon_iX_i|^p$ into a Rademacher sum with fixed coefficients, and Khintchine's inequality gives the comparison with $(\sum X_i^2)^{p/2}$ pointwise in expectation. Pages needed: symmetrization of centred sums and Khintchine's inequality.

## Depends on

- [Kolmogorov's maximal inequality for finitely-valued variables](../kolmogorov-maximal-inequality-theorem/kolmogorov-maximal-inequality.md)
- [Khintchine inequality](../../concentration-inequalities/khintchine-inequality.md)

## Proof depends on

- [Kolmogorov's maximal inequality for finitely-valued variables](../kolmogorov-maximal-inequality-theorem/kolmogorov-maximal-inequality.md)
- [Khintchine inequality](../../concentration-inequalities/khintchine-inequality.md)

## Sources

- J. Marcinkiewicz and A. Zygmund, Sur les fonctions indépendantes, Fundamenta Mathematicae 29 (1937), 60-90, <https://doi.org/10.4064/fm-29-1-60-90>
- A. Gut, Probability: A Graduate Course, 2nd ed., Springer Texts in Statistics, Springer (2013), Chapter 3 (Inequalities), <https://doi.org/10.1007/978-1-4614-4708-5>
