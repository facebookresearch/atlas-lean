# Gaussian fluctuations of the generalized Pólya urn

Let $U_n$ be the column of counts after $n$ draws in the [generalized Pólya urn](generalized-polya-urn.md) with $d\ge 2$ colours, fixed nonzero initial counts, uniform draws and nonnegative integer additions of finite second moment. Suppose the mean addition matrix $A$ is irreducible with Perron root $\lambda_1>0$. Write $v$ for the positive column with $v^{\mathsf T}A=\lambda_1v^{\mathsf T}$ and $\sum_{j=1}^d v_j=1$. Let $\lambda_2$ be second among the complex eigenvalues of $A$ ordered by decreasing real part, with multiplicities.

If $\operatorname{Re}\lambda_2<\lambda_1/2$, there is a centered Gaussian vector $G$ in $\mathbb R^d$, possibly degenerate, such that

$$
\frac{U_n-n\lambda_1v}{\sqrt n}\longrightarrow G
\quad\text{in distribution as } n\to\infty.
$$

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)

## Proof depends on

- [Urn branching process with a split counter](urn-branching-process.md)
- [Athreya–Karlin embedding at successive splits](urn-at-split-times.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [Gaussian limit off the Perron direction at urn split times](urn-stopped-projection.md)

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §1, pp. 1–3, §2, (2.1)–(2.3) and (A1)–(A6), pp. 4–6, Theorem 3.22, p. 18, and its proof, pp. 61–62. Here all activities are one, the drawn ball is retained, and Janson's matrix is $A^{\mathsf T}$.
