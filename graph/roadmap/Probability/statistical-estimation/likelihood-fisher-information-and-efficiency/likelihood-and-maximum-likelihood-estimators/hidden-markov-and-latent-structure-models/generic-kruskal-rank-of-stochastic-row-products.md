# Generic Kruskal rank of stochastic row-wise tensor products

Let $r,q,a_1,\ldots,a_q$ be positive integers. For each $j\in\{1,\ldots,q\}$, let $A_j$ be a real $r\times a_j$ matrix with nonnegative entries and row sums one. Set $a=\prod_{j=1}^q a_j$, and write $A$ for the row-wise tensor product of the $A_j$, an $r\times a$ matrix. The row Kruskal rank $\operatorname{rank}_{K}(A)$ is the largest integer $t\in\{0,\ldots,r\}$ such that every selection of $t$ distinct rows of $A$ is linearly independent over $\mathbb R$; the empty selection is independent. Write $\operatorname{rank}(A)$ for the dimension of the real row span.

Consider the affine space $H$ of tuples of real matrices of the specified shapes with each row sum equal to one, and its subset $\Theta$ of tuples with nonnegative entries. There is a proper algebraic subset $E$ of $H$ such that for every tuple $(A_1,\ldots,A_q)\in\Theta\setminus E$,

$$
\operatorname{rank}_{K}(A)=\operatorname{rank}(A)=\min(r,a).
$$

Here proper algebraic means cut out in $H$ by finitely many real polynomial equations whose common zero set is not all of $H$. In particular this genericity claim is relative to the row-sum constraints, not to the ambient space of unrestricted matrices.

## Depends on

- [Row-wise tensor product of matrices](row-wise-tensor-product.md).

## Proof depends on

- The determinantal criterion for independence of a specified set of rows, applied to the polynomial entries of the row-wise product.
- Unique prime factorization and the Vandermonde determinant formula. Choose distinct positive primes for the columns across all factors and, before row normalization, fill each column with successive powers of its prime starting at exponent zero. The product columns are powers of distinct products of primes. This gives one full-size nonzero minor; simultaneous row permutations give a witness for each required set of rows.
- Invariance of row independence under nonzero row scaling. The witnesses have positive entries, so normalizing each factor row gives witnesses in $\Theta$ without changing which sets of product rows are independent.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §8, Lemma 13 and the following stochastic row normalization argument (arXiv pp. 23–24). <https://arxiv.org/pdf/0809.5032>
