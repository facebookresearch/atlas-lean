# A free basis over the ring of border coefficients

Let $K$ be a field, $P=K[x_1,\ldots,x_n]$ with $n\geq1$, and $O=\{t_1,\ldots,t_\mu\}$ a finite nonempty order ideal of monomials, with border $\partial O=\{b_1,\ldots,b_\nu\}$. List the $t_i$ by nondecreasing total degree. Write $C=(c_{ij})_{1\leq i\leq\mu,\ 1\leq j\leq\nu}$ for independent coefficient variables over $K$. Let $B_O$ be the quotient of $K[C]$ by the commutator equations. Write $\bar g_j$ for the generic border relations with their coefficients mapped to $B_O$. In the $B_O$-algebra

$$U_O=B_O[x_1,\ldots,x_n]/(\bar g_1,\ldots,\bar g_\nu),$$

the classes of $t_1,\ldots,t_\mu$ form a basis as a $B_O$-module. This is freeness over the coefficient ring itself, not only a vector-space basis after choosing coefficients in $K$.

## Depends on

- [Commutator equations on the border coefficients](coefficient-ring.md)
- [A border prebasis with independent coefficients](generic-relations.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Columns of the generic multiplication matrices](matrix-columns.md)
- [Commutator equations on the border coefficients](coefficient-ring.md)
- [A border prebasis with independent coefficients](generic-relations.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

The required universal-family theorem establishes spanning and linear independence over the commutator quotient before specialization.

## Sources

- M. Kreuzer, L. N. Long and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, Definition 3.1(d) and Theorem 3.2, p. 7; the authors recall the freeness theorem there.
