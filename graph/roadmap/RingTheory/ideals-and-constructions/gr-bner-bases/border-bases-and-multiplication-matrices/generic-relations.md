# A border prebasis with independent coefficients

Let $K$ be a field, $P=K[x_1,\ldots,x_n]$ with $n\geq1$, and $O=\{t_1,\ldots,t_\mu\}$ a finite nonempty order ideal of monomials, with border $\partial O=\{b_1,\ldots,b_\nu\}$. List the $t_i$ by nondecreasing total degree. Write $C=(c_{ij})_{1\leq i\leq\mu,\ 1\leq j\leq\nu}$ for independent coefficient variables over $K$. In the polynomial algebra $K[C][x_1,\ldots,x_n]$, the **generic $O$-border prebasis** is the list

$$g_j=b_j-\sum_{i=1}^{\mu}c_{ij}t_i\qquad(1\leq j\leq\nu).$$

Here $b_j$ and $t_i$ are monomials in the $x$ variables, whereas $c_{ij}$ belong to the coefficient ring.

## Depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Border relations with tails in the order ideal](prebasis.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None; this is a definition.

## Expansion

Build the polynomial coefficient ring freely on pairs consisting of a term of the [order ideal](order-ideal-and-border.md) and a term of its border, then use it as the coefficient ring for the [ordinary prebasis relations](prebasis.md). The [total arrow grading](total-arrow-degree.md) makes the [generic relations homogeneous in the combined grading](generic-relations-arrow-homogeneity.md). Restricting the ordinary degrees of the tail monomials gives the [degree-filtered generic border prebasis](degree-filtered-generic-prebasis.md) and the [homogeneous generic border prebasis](homogeneous-generic-prebasis.md).

## Sources

- M. Kreuzer, L. N. Long and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, Assumption 2.2, p. 4, and Definition 3.1(a), p. 6.
