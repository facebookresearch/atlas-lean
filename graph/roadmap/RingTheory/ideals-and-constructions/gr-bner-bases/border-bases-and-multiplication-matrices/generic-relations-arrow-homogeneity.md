# Generic border relations are homogeneous in total arrow degree

**Lemma (Kreuzer, Long and Robbiano, §3, proof of Proposition 3.5, p. 8).** Let $K$ be a field and let $O=\{t_1,\ldots,t_\mu\}$ be a finite nonempty order ideal of monomials in $K[x_1,\ldots,x_n]$, with $n\geq 1$ and border $\partial O=\{b_1,\ldots,b_\nu\}$. Let $K[C]$ be the polynomial ring in the independent coefficients $c_{ij}$ indexed by the pairs $(t_i,b_j)$. Extend its total arrow grading to $K[C][x_1,\ldots,x_n]$ by giving every $x_r$ degree $1$. For each $1\leq j\leq\nu$, the generic border relation

$$g_j=b_j-\sum_{i=1}^{\mu}c_{ij}t_i$$

is homogeneous of degree $\deg(b_j)$ in this grading, where $\deg$ denotes ordinary total degree in the $x$ variables.

**Proof.** The head $b_j$ has degree $\deg(b_j)$ in the extended grading. Every tail summand $c_{ij}t_i$ has that same degree: the coefficient contributes $\deg(b_j)-\deg(t_i)$ and the monomial contributes $\deg(t_i)$.

## Depends on

- [A border prebasis with independent coefficients](generic-relations.md)
- [Total arrow degree on the border coefficients](total-arrow-degree.md)

## Proof depends on

- [Total arrow degree on the border coefficients](total-arrow-degree.md)

## Sources

- M. Kreuzer, L. N. Long and L. Robbiano, [*Computing subschemes of the border basis scheme*](https://arxiv.org/pdf/1910.09426v1), Internat. J. Algebra Comput. 30 (2020), 1671–1716; arXiv:1910.09426v1, §3, Definition 3.4, p. 7, and the opening of the proof of Proposition 3.5, p. 8.
