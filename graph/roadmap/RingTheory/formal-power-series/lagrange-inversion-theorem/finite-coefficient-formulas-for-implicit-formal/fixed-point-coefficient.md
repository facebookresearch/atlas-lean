# Finite coefficients of the implicit fixed point over the rationals

Let $R$ be a commutative ring containing $\mathbb Q$ as a unital subring. Let $w=(w_i)_{i\in I}$ be a family of indeterminates indexed by any set $I$. Take $G\in R[[z,w]]$. Assume $G(0,0)=G_z(0,0)=0$, with subscript denoting formal differentiation in the first variable. Let $\phi\in R[[w]]$ be the unique solution of $\phi=G(\phi,w)$ with $\phi(0)=0$. For a finitely supported $\alpha\in\mathbb N^{(I)}$, set $w^\alpha=\prod_i w_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. Brackets extract the indicated monomial coefficient. With $\zeta$ denoting the first indeterminate,

$$
[w^\alpha]\phi(w)=\sum_{m=1}^{2|\alpha|-1}\frac{1}{m}[\zeta^{m-1}w^\alpha]G(\zeta,w)^m.
$$

For $\alpha=0$ the sum is empty.

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md), for the copy of the rationals in the coefficient ring.
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md)
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for a single derivative in the first variable.

## Proof depends on

- [Finite coefficients of a substituted implicit series over the rationals](substituted-series-coefficient.md), with $H(z,w)=z$.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for a single derivative in the first variable.

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* **61A** (2009), B61Ad, final version of 15 July 2009, §3, Theorem 3.6, pp. 13–14, equation (3.14) on p. 14.
