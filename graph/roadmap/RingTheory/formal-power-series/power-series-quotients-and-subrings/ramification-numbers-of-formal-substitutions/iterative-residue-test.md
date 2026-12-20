# An iterative residue test for the lower ramification numbers

Let $K$ be a field of odd prime characteristic $p$, let $1\le q\le p-1$ be an integer, and take $f\in K[[z]]$ with $f(0)=0$ and $\operatorname{ord}_z(f(z)-z)=q+1$. Here the order is the least exponent with nonzero coefficient, with order $+\infty$ for the zero series.

The residue fixed point index at the origin and the iterative residue are the following elements of $K$:

$$
\operatorname{index}(f)=[z^{-1}]\frac{1}{z-f(z)},\qquad
\operatorname{resit}(f)=\frac{q+1}{2}-\operatorname{index}(f).
$$

The coefficient is taken in the formal Laurent series field $K((z))$. For each integer $n\ge 0$, define the lower ramification number $i_n(f)$ to be one less than the order of $f^{\circ p^n}(z)-z$, where $f^{\circ p^n}$ is the $p^n$-fold iterate by composition. If that iterate is the identity, set $i_n(f)=+\infty$.

Then $f$ is **$q$-ramified** precisely when its iterative residue is nonzero. Explicitly,

$$
\left(\text{for every } n\ge 0,\quad i_n(f)=q\sum_{j=0}^{n}p^j\right)
\quad\Longleftrightarrow\quad \operatorname{resit}(f)\ne 0.
$$

The equality on the left is an equality of ramification numbers, not an equality modulo $p$; the fraction on the right in the definition of $\operatorname{resit}(f)$ is evaluated in $K$.

## Depends on

- [Formal power series](../../README.md) and [Adic evaluation of a power series](../power-series-coordinates-on-a-tower-with-prescri/adic-eval.md), for substitution into $K[[z]]$ of a series with zero constant term.
- [Order of a formal power series](../../units-order-and-completion/order-of-a-power-series.md), for $\operatorname{ord}_z$ with order $+\infty$ for the zero series.
- [Formal Laurent series](../../hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md) and [The fraction field of the power series ring over a field](../../hahn-series/formal-laurent-series-basics/field-of-fractions.md), for $1/(z-f(z))$ as an element of $K((z))$ and its $z^{-1}$ coefficient.
- Nordqvist–Rivera-Letelier, Definition 1 (p. 2) and §1.2 (p. 3), for the fixed point multiplicity, the residue fixed point index and the lower ramification numbers, which no page states.

## Proof depends on

- Nordqvist–Rivera-Letelier, Propositions 1 and 2 (§§2.2–2.3, pp. 7–10): invariance of the residue fixed point index and reduction to a normal form, allowing a finite extension of the coefficient field. The lower ramification numbers are unchanged by conjugacy (§1.2).
- In §4.1, Proposition 6 (pp. 15–17) uses the Main Lemma and Lemma 5 to track the first possible nonzero term of each $p^n$-fold iterate of the normal form minus the identity. Its leading coefficient test gives the criterion in terms of the iterative residue.

## Expansion

Use the normal form and the coefficient induction in §4.1 to prove the equivalence for all iterates, retaining the case where an iterate equals the identity.

## Related results

- [A coefficient test for exact period under formal substitution](https://github.com/facebookresearch/atlas-lean/blob/cbd1042790414af2e841585743e5e0a4c6abf0dc/graph/roadmap/RingTheory/formal-power-series/power-series-quotients-and-subrings/periodic-formal-substitutions/exact-period.md), for a prescribed period prime to the characteristic rather than the orders of agreement considered here.

## Sources

- Jonas Nordqvist and Juan Rivera-Letelier, [*Residue fixed point index and wildly ramified power series*](https://doi.org/10.1112/jlms.12325), *Journal of the London Mathematical Society* (2) **102** (2020), no. 2, 470–497. Locators refer to [arXiv:1904.04494v1](https://arxiv.org/pdf/1904.04494v1): Definition 1, p. 2; §1.2, (1.4)–(1.5) and Theorem 2, p. 3; proofs in §3.2, pp. 12–14, and §4.1, pp. 15–17. The authors attribute the iterative residue in the complex setting to Écalle.
