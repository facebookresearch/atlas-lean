# Columns of the generic multiplication matrices

Let $K$ be a field, $P=K[x_1,\ldots,x_n]$ with $n\geq1$, and $O=\{t_1,\ldots,t_\mu\}$ a finite nonempty order ideal of monomials, with border $\partial O=\{b_1,\ldots,b_\nu\}$. List the $t_i$ by nondecreasing total degree. Write $C=(c_{ij})_{1\leq i\leq\mu,\ 1\leq j\leq\nu}$ for independent coefficient variables over $K$. For $1\leq r\leq n$, the generic multiplication matrix $A_r$ is a $\mu$-by-$\mu$ matrix over $K[C]$. Its column $j$ is determined by the single monomial $x_rt_j$:

- If $x_rt_j=t_s$ belongs to $O$, column $j$ is the $s$th coordinate vector (entry one in row $s$, zero elsewhere).
- If $x_rt_j=b_s$ belongs to $\partial O$, column $j$ is $(c_{1s},\ldots,c_{\mu s})^{\mathsf T}$.

Thus the border label selects a column of the coefficient table, while the matrix column is indexed by an element of $O$.

## Depends on

- [A border prebasis with independent coefficients](generic-relations.md)
- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

None; this is a definition.

## Expansion

Build the columns in the free coordinate module over $K[C]$ using the fixed order of the monomials.

## Sources

- M. Kreuzer, L. N. Long and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, Assumption 2.2, p. 4, and Definition 3.1(b), p. 6.
