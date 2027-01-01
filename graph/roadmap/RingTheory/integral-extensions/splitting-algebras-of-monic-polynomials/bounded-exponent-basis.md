# A free basis of bounded monomials in the universal roots

Let $A$ be a commutative ring with identity and $f\in A[T]$ a monic polynomial of degree $n\geq1$. Write $S$ for its splitting algebra and $\tau_1,\ldots,\tau_n$ for the ordered universal roots. As an $A$-module, $S$ is free. A basis is indexed by the tuples $(m_2,\ldots,m_n)$ with $0\leq m_i<i$; the corresponding element is

$$\tau_2^{m_2}\tau_3^{m_3}\cdots\tau_n^{m_n}.$$

The bound depends on the label of the root. The first root has no positive exponent in this list.

## Depends on

- [The coefficient presentation of the splitting algebra](presentation.md)
- [The splitting algebra by successive adjunction of roots](successive-adjunction.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

- [The splitting algebra by successive adjunction of roots](successive-adjunction.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [A power basis for one root-adjunction stage](root-adjunction-stage-power-basis.md)

## Expansion


The [power basis for one root-adjunction stage](root-adjunction-stage-power-basis.md) gives the exponent bound at each stage; at residual degree $1$, the basis consists of $1$ alone. To finish, use descending induction: first expand an element in the power basis over the preceding ring, then expand each coefficient in that ring's basis over $A$. Uniqueness at both levels gives uniqueness of the resulting expansion in bounded monomials.

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.10, Proposition and proof, p. 5, for the displayed basis; §1.7, pp. 4–5, for the ordering of the adjunctions.
