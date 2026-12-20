# Columns of the generic multiplication matrices

Let $K$ be a field, let $n\geq 1$, and let $O=\{t_1,\ldots,t_\mu\}$ be a finite nonempty order ideal of monomials in $P=K[x_1,\ldots,x_n]$. Fix the order of the $t_j$ so that $\deg(t_1)\leq\cdots\leq\deg(t_\mu)$, where $\deg$ denotes total degree. Enumerate the border as $\partial O=\{b_1,\ldots,b_\nu\}$. Write $K[C]$ for the polynomial ring over $K$ in the independent indeterminates $c_{is}$, one for each $1\leq i\leq\mu$ and $1\leq s\leq\nu$.

For $1\leq r\leq n$, the **$r$-th generic multiplication matrix** for $O$ is the $\mu\times\mu$ matrix $A_r$ over $K[C]$ defined by the following rule for every $1\leq j\leq\mu$:

$$
A_r e_j=\begin{cases}
e_s & \text{if }x_rt_j=t_s\in O,\\
\displaystyle\sum_{i=1}^{\mu}c_{is}e_i & \text{if }x_rt_j=b_s\in\partial O.
\end{cases}
$$

Here $e_i$ is the $i$-th standard column vector of $K[C]^\mu$. The two cases are disjoint and exhaustive by the definition of the border. The index $j$ labels the column of $A_r$; in the border case the index $s$ selects the column of the coefficient table. The matrices are defined over $K[C]$, before imposing any commutator equations.

## Depends on

- [A finite order ideal of monomials and its border](order-ideal-and-border.md)
- [A border prebasis with independent coefficients](generic-relations.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Sources

- M. Kreuzer, L. N. Long, and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, Definition 2.1(b) and Assumption 2.2, p. 4, and Definition 3.1(a)–(b), p. 6.
