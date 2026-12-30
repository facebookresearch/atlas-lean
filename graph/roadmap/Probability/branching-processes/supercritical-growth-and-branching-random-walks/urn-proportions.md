# Strong law for generalized Pólya urn proportions

Let $U_n$ be the column of counts after $n$ draws in the [generalized Pólya urn](generalized-polya-urn.md), with a fixed nonzero start, uniform draws and nonnegative integer additions of finite second moment. Suppose the matrix $A$ of mean additions, with drawn colours indexing rows, is irreducible and has Perron root $\lambda_1>0$. Let $v$ be the positive column with $v^{\mathsf T}A=\lambda_1v^{\mathsf T}$ and $\sum_{j=1}^d v_j=1$.

The proportions of balls in the urn satisfy

$$
\frac{U_n}{|U_n|}\longrightarrow v\quad\text{almost surely as }n\to\infty,
\qquad |U_n|=\sum_{j=1}^d U_{n,j}.
$$

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)

## Proof depends on

- [Urn branching process with a split counter](urn-branching-process.md)
- [Athreya–Karlin embedding at successive splits](urn-at-split-times.md)
- [Perron growth of the urn population and its split count](urn-perron-growth.md)

## Sources

- U. Gangopadhyay and K. Maulik, [*Almost Sure Convergence of Randomized Urn Models with Application to Elephant Random Walk*](https://arxiv.org/abs/1909.10862v3), Statistics & Probability Letters 191 (2022), 109642, arXiv:1909.10862v3, §1, pp. 1–2, and Theorem 2.3, p. 3, first limit of (2) in Theorem 2.2 (i.i.d. replacement matrices; here the initial counts are fixed and the entries have finite second moments).
