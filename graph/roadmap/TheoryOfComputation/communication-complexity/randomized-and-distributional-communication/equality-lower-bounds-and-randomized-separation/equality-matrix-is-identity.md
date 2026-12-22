# Communication matrix of equality is the identity matrix

For every integer $n \ge 0$ and every field $K$, the communication matrix $M_{\mathrm{EQ}_n}$ of the $n$-bit equality function $\mathrm{EQ}_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ over $K$ equals the $2^n \times 2^n$ identity matrix $I_{2^n}$, and therefore has rank $\operatorname{rank}_K(M_{\mathrm{EQ}_n}) = 2^n$.

## Statement

Let $n \in \mathbb{N}$ and let $K$ be a field. Index rows and columns by $\{0,1\}^n$, which has cardinality $2^n$. The communication matrix $M_{\mathrm{EQ}_n}$ over $K$ has entries

$$
(M_{\mathrm{EQ}_n})_{x, y} = \begin{cases} 1_K & \text{if } x = y, \\ 0_K & \text{if } x \ne y, \end{cases}
$$

for all $x, y \in \{0,1\}^n$. Hence $M_{\mathrm{EQ}_n} = I_{2^n}$ and

$$
\operatorname{rank}_K(M_{\mathrm{EQ}_n}) = 2^n.
$$

## Proof

By definition of $\mathrm{EQ}_n$, the entry at $(x, y)$ is $1_K$ if and only if $x = y$, which is the Kronecker delta $\delta_{x, y}$, i.e. the $2^n \times 2^n$ identity matrix $I_{2^n}$. Over any field $K$ (since $1_K \ne 0_K$), the $2^n$ standard basis vectors $e_x$ for $x \in \{0,1\}^n$ are linearly independent and span the column space of $I_{2^n}$, so $\operatorname{rank}_K(I_{2^n}) = 2^n$. For the boundary case $n = 0$, $\{0,1\}^0$ is a singleton, $I_1 = (1_K)$, and $\operatorname{rank}_K(I_1) = 1 = 2^0$.

## Expansion

Statement prerequisites:

- [Communication matrix](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-matrix.md)
- [Equality function](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/eq-fn.md)

Proof prerequisites:

- [Communication matrix](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-matrix.md)
- [Equality function](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/eq-fn.md)

## Background

- [Deterministic communication complexity of equality](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity-eq-fn.md): $D(\mathrm{EQ}_n) = n + 1$ for $n \ge 1$; with the log-rank bound, the rank $2^n$ gives $D(\mathrm{EQ}_n) \ge n$.
- [Equality of empty strings](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity-eq-fn-zero.md): $D(\mathrm{EQ}_0) = 0$.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 1.4, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948). (not read; unverified)
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University Press, 2020, Chapter 2 (Lower Bounds Based on Rank), [https://doi.org/10.1017/9781108671644](https://doi.org/10.1017/9781108671644). (not read; unverified)
