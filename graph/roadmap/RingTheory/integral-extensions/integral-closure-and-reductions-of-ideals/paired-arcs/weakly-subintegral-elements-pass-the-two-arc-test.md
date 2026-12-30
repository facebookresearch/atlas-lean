# Weakly subintegral elements pass the two-arc test

Let $R$ be a discrete valuation ring with uniformizer $z$ and a residue field of characteristic zero, let $A$ be a commutative ring with an ideal $I$, and let $\rho_1,\rho_2:A\to R$ be ring homomorphisms. Let $h\in A$, and suppose that there are an integer $q\ge0$ and coefficients $a_i\in I^i$, $1\le i\le2q+1$, with

$$
h^n+\sum_{i=1}^n\binom nia_ih^{n-i}=0\qquad(q+1\le n\le2q+1).
$$

Then

$$
\bigl(\rho_1(h),\rho_2(h)\bigr)\in\sum_{f\in I}R\,\bigl(\rho_1(f),\rho_2(f)\bigr)+z\bigl(\rho_1(I)R\oplus\rho_2(I)R\bigr).
$$

This is one direction of the [two-arc test](relative-module-test.md) for the weak subintegral closure. It uses only the displayed equations and that the residue field of $R$ has characteristic zero. The ring $A$ need not be local or of finite dimension, and there is no condition on the ideal $I$ or on the points of $\operatorname{Spec}A$ from which the maps $\rho_i$ come.

The reason is a fact on polynomials over a field of characteristic zero. For given $b_1,\dots,b_{2q+1}$ and $b_0=1$ the polynomials $p_n(T)=\sum_{i=0}^n\binom nib_iT^{n-i}$ with $q+1\le n\le2q+1$ have at most one common root.

## Depends on

- [The relative two-arc condition in terms of leading coefficients](leading-coefficients-along-two-arcs.md)

## Proof depends on

- [The relative two-arc condition in terms of leading coefficients](leading-coefficients-along-two-arcs.md)
- [Coefficients of the formal derivative](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md) and [root multiplicity after formal differentiation](../../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/root-multiplicity-after-formal-differentiation.md), for the common root
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), counted with multiplicity

## Expansion

Compare the argument with the proof of the cited theorem, which uses the map of blow-ups instead.

## Sources

- Terence Gaffney and Marie A. Vitulli, *Weak subintegral closure of ideals*, *Advances in Mathematics* **226** (2011), no. 3, 2089–2117, <https://doi.org/10.1016/j.aim.2010.09.020>; in arXiv:0708.3105v2, §2, (3), p. 7, for the equations, and Theorem 5.9, pp. 23–24, for the statement in the case of varieties.
- The form given here and its proof are derived here.
