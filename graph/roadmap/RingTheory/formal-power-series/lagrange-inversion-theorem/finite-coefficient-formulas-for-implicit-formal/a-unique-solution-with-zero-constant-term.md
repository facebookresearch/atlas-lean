# A unit derivative gives a unique implicit formal series

Let $R$ be a commutative ring with identity and $w=(w_i)_{i\in I}$ a family of indeterminates, possibly infinite. For $F\in R[[z,w]]$, let $F(0,0)$ be its constant coefficient and $F_z$ its formal partial derivative in the distinguished variable $z$.

Suppose $F(0,0)=0$ and $F_z(0,0)$ is a unit in $R$. There is exactly one $\phi\in R[[w]]$ with $\phi(0)=0$ such that $F(\phi(w),w)=0$.

In fixed-point form, take $F(z,w)=z-G(z,w)$. The hypotheses then say $G(0,0)=0$ and $1-G_z(0,0)$ is a unit; the conclusion is existence and uniqueness of a zero-constant-term solution of $\phi(w)=G(\phi(w),w)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for formal partial differentiation in one variable (the one-entry list).

## Proof depends on

- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md), to invert the coefficient of the unknown term at each degree.

Writing $G=\sum_{j\ge0}g_j(w)z^j$, separate $g_1(0)\phi$ from the right side. After this term is moved to the left, equation (3.3) determines each coefficient of positive total degree from lower degrees; the same recursion constructs the solution.
- [The normalized fixed-point expression depends on lower-degree coefficients](normalized-fixed-point-lower-degree-coefficients.md)

## Expansion


The coefficient lemma isolates the lower-degree dependence in Sokal’s equation (3.3). Use it to construct the zero-constant-term series by total-degree induction, prove that it is the unique solution of the fixed-point equation, and transfer the result to the implicit equation via $F(z,w)=z-G(z,w)$.

## Related results

- [The coefficient of a multivariate formal substitution](https://github.com/facebookresearch/atlas-lean/blob/091b3ffa3023037ad0bd297f96b0c6780c72dadb/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/coefficient-formula.md)
- [Substituting the constructed reverse into a series](https://github.com/facebookresearch/atlas-lean/blob/8fb5f9be9613bcb8c61f067a47beef2a0080578d/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/reverting-a-formal-power-series/a-right-inverse.md)

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* 61A (2009), article B61Ad, final version of 15 July 2009, §3, Proposition 3.1(a)–(b) and equations (3.1)–(3.3), pp. 9–10.
