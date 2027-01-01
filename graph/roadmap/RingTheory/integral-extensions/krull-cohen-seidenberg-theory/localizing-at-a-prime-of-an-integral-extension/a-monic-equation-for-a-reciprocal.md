# A monic equation for a reciprocal

Let $R\subseteq S$ be commutative rings with the same identity and let $y,z\in S$ satisfy
$yz=1$. Suppose that for some integer $d\ge 1$ and $a_0,\ldots,a_{d-1}\in R$,

$$
z^d+\sum_{j=0}^{d-1} a_jz^j=0.
$$

Then the inverse of $y$ belongs to $R[y]$, the subring of $S$ consisting of polynomial
expressions in $y$ with coefficients in $R$. More precisely,

$$
z=-\sum_{j=0}^{d-1} a_j y^{d-1-j}.
$$

## Depends on

- [Commutative ring](../../../../Algebra/rings-and-fields/commutative-ring.md)
- [Subring](../../../../Algebra/rings-and-fields/subring.md), here required to contain the identity.
- [Polynomial ring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Integrality via monic polynomials](../../integral-extension.md)

## Proof depends on

- The power laws in a commutative ring and distributivity over a finite sum.

## Expansion

Check the calculation in the commit message, including $d=1$, and compare its localization
application with the solution to Exercise (14.5).

## Sources

The formula is derived here. For the localization problem see Allen Altman and Steven Kleiman,
*A Term of Commutative Algebra*, 1 September 2013, Exercise (14.5), p. 85, solution p. 211.
