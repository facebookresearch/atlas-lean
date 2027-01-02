# Four summands in neighboring clusters

Let $\mathcal A$ be a cluster algebra of geometric type with skew-symmetric exchange matrices ($B^{\mathsf T}=-B$), tropical coefficient semifield $\mathbb P$ and $S=\mathbb Z_{\ge0}[\mathbb P]$. Write $\mathbf x_t=(x_{1;t},\ldots,x_{N;t})$ for the cluster at vertex $t$ in the tree of labeled seeds. Let $u$ be a cluster variable. Choose $t_0$ minimizing the distance to $t$ among **all** vertices whose cluster contains $u$. Assume the path from $t_0$ to $t$ has at least two edges. Write $d',d$ for its last two labels in that order. Choose $e\in\{1,\ldots,N\}$ distinct from both $d'$ and $d$.

Let $z_d,z_e$ be the respective replacements for $x_{d;t},x_{e;t}$ upon single mutations at $t$ in directions $d,e$. Let $w_e$ be the new entry in position $e$ after mutating from $t$ first in $d$ and then in $e$. Put

$$
R=S[x_{f;t}^{\pm1}:1\le f\le N,\ f\notin\{d,e\}].
$$

There exist $A,B,C,D$ in the ambient field with $u=A+B+C+D$ and

$$
\begin{aligned}
 A&\in R[z_d,w_e], & B&\in R[z_d,x_{e;t}],\\
 C&\in R[x_{d;t},x_{e;t}], & D&\in R[x_{d;t},z_e].
\end{aligned}
$$

Here brackets over $R$ allow finite sums of products with coefficients in $R$ and only nonnegative powers of the two displayed entries.

## Depends on

- [Coefficient semifields and geometric type](coefficient-semifields.md)
- [Patterns and the coefficient subalgebra of cluster variables](patterns-and-the-coefficient-subalgebra-of-cluster-variables.md)
- [Laurent polynomials in the initial cluster](../laurent-subalgebra.md), for the powers allowed in directions other than $d,e$.

## Proof depends on

- [Matrix mutation](../matrix-mutation.md)

## Expansion

Separate the first cases of the induction on path length from the longer alternating suffixes. Track the four allowed pairs of variables through substitution. Isolate the estimates that exclude negative powers in the two distinguished directions.

## Sources

- Kyungyong Lee and Ralf Schiffler, [*Positivity for cluster algebras*](https://arxiv.org/pdf/1306.2415v3), arXiv:1306.2415v3 (11 October 2014), Theorem 4.1, pp. 14–15, existence assertion only; §5, p. 16, for the induction setup.
- The [arXiv record](https://arxiv.org/abs/1306.2415) identifies v3 as the final version accepted for *Annals of Mathematics* (listing read 19 December 2026). Journal edition: [*Ann. of Math.* (2) **182** (2015), no. 1, 73–125](https://doi.org/10.4007/annals.2015.182.1.2) (not read; unverified).
