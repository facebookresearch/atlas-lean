# Commutator equations on the border coefficients

Let $K$ be a field, $P=K[x_1,\ldots,x_n]$ with $n\geq1$, and $O=\{t_1,\ldots,t_\mu\}$ a finite nonempty order ideal of monomials, with border $\partial O=\{b_1,\ldots,b_\nu\}$. List the $t_i$ by nondecreasing total degree. Write $C=(c_{ij})_{1\leq i\leq\mu,\ 1\leq j\leq\nu}$ for independent coefficient variables over $K$. Form the generic multiplication matrices $A_1,\ldots,A_n$. The defining ideal of the border basis scheme for $O$ in the coefficient ring $K[C]$ is

$$D=\big( (A_rA_s-A_sA_r)_{ij}:1\leq r<s\leq n,\ 1\leq i,j\leq\mu\big).$$

Its affine coordinate ring is $B_O=K[C]/D$. All entries of each commutator are used, not just the traces or determinants of the matrices.

## Depends on

- [Columns of the generic multiplication matrices](matrix-columns.md)
- [A border prebasis with independent coefficients](generic-relations.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

The defining relations are entries of products of finite square matrices, regarded as polynomials in the independent coefficient variables.

## Sources

- M. Kreuzer, L. N. Long and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, Definition 3.1(c), p. 6.
