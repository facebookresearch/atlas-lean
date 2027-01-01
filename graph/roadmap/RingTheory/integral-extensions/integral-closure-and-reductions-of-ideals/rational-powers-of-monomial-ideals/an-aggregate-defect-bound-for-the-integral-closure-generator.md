# An aggregate defect bound for the integral-closure generator

Let $L$ be a monomial ideal in $K[x_1,\ldots,x_d]$ over a field $K$, with $d\ge 1$. Let $x^b$ be a minimal monomial generator of the integral closure $\overline L$, with $b\in\mathbb Z_{\ge 0}^d$. There is no such generator for $L=0$.

Write $\operatorname{np}(L)$ for the convex hull in $\mathbb R^d$ of the exponents of the minimal monomial generators of $L$. Consider the section

$$
C=\{c\in\operatorname{np}(L): c_i\le b_i\text{ for }1\le i\le d\}.
$$

There is a point $c\in C$ maximizing the coordinate sum on $C$ such that

$$
0\le b_i-c_i<1\quad(1\le i\le d),\qquad
\sum_{i=1}^d(b_i-c_i)\le d-1.
$$

If $c_i<b_i$ for every $i$, then the maximum value $\sum_{i=1}^d c_i$ is an integer. In dimension one, $b$ itself belongs to $\operatorname{np}(L)$.

## Depends on

- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Integral dependence over an ideal](../integral-over-an-ideal.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [Strict unit-box control for minimal integral monomials](strict-unit-box-control-for-minimal-integral-monomials.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Supremum of a linear functional on a convex hull](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/s-sup-image-convex-hull.md)

## Sources

- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, *Computing rational powers of monomial ideals*, *Journal of Symbolic Computation* **116** (2023), 39–57, <https://doi.org/10.1016/j.jsc.2022.08.018>; in the numbering of arXiv:2101.10462v2, Lemma 2.5(3) and Remark 3.3, pp. 3–5 (not read; unverified), for the question.
- The statement in this form is derived here.
