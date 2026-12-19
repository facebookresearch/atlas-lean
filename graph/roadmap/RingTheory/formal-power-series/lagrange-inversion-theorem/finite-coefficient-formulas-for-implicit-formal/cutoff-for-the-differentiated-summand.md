# The cutoff for the differentiated summand

Let $R$ be a commutative ring containing $\mathbb Q$ as a unital subring. Let $w=(w_i)_{i\in I}$ be a family of indeterminates indexed by any set $I$. Take $G,H\in R[[z,w]]$. Assume $G(0,0)=G_z(0,0)=0$, with subscript denoting formal differentiation in the first variable. For a finitely supported $\alpha\in\mathbb N^{(I)}$, set $w^\alpha=\prod_i w_i^{\alpha_i}$ and $|\alpha|=\sum_i\alpha_i$. Brackets extract the indicated monomial coefficient. For every integer $m\geq1$ with $m>2|\alpha|-1$,

$$
[\zeta^{m-1}w^\alpha]\left(H_\zeta(\zeta,w)G(\zeta,w)^m\right)=0,
$$

where $\zeta$ denotes the first indeterminate. The comparison with $2|\alpha|-1$ is in the integers.

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md), for the copy of the rationals in the coefficient ring.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for a single derivative in the first variable.

## Proof depends on

- [Weighted order of a multivariate series](weighted-order-of-a-series.md)
- [A lower bound on weighted order from vanishing coefficients](weighted-order-from-coefficients.md)
- [A lower bound on the weighted order of a product](weighted-order-product-bound.md)
- [A lower bound on the weighted order of a power](weighted-order-power-bound.md)
- [Coefficients below the weighted order vanish](coefficient-below-weighted-order.md)

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* **61A** (2009), B61Ad, final version of 15 July 2009, §3, second proof of Theorem 3.6, p. 14, immediately after (3.17), applying the estimate of Remark 2.4, p. 5, to formal series.
