# k-ordered quadratic word equations

A quadratic word equation is $k$-ordered when both sides can be cut into corresponding consecutive blocks, each pair of blocks using its own set of at most $k$ variables.

Let $k \ge 1$, let $\Sigma$ be an alphabet of constants, and let $X$ be a set of variables. A [quadratic word equation](restricted-classes-of-word-equations.md) $\alpha = \beta$, with $\alpha, \beta \in (X \cup \Sigma)^*$, is **$k$-ordered** if there are pairwise disjoint sets $X_1, \dots, X_\ell \subseteq X$, each with $|X_i| \le k$, and words $\alpha_i, \beta_i \in (X_i \cup \Sigma)^*$ such that

$$
\alpha = \alpha_1 \alpha_2 \cdots \alpha_\ell
\quad\text{and}\quad
\beta = \beta_1 \beta_2 \cdots \beta_\ell.
$$

The order of variables inside one pair $\alpha_i,\beta_i$ is unrestricted. The bound applies to each $X_i$, not to the total number of variables or blocks. For example,

$$
x_1x_2x_3x_4x_5x_6 = x_3x_2x_1x_6x_4x_5
$$

is $3$-ordered but not $2$-ordered.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Definition 18 and the paragraph immediately preceding it (definition, unrestricted local order, and the $3$-ordered but not $2$-ordered example).
