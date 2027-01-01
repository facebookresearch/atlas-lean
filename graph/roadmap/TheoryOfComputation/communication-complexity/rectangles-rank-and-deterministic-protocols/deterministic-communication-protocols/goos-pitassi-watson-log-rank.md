# Göös–Pitassi–Watson theorem: quadratic separation between communication complexity and log-rank

Deterministic communication complexity can be at least quadratic in the logarithm of the real rank of the communication matrix, up to polylogarithmic factors, refuting any power-law upper bound with fixed exponent below $2$ in the Log-Rank Conjecture.

**Theorem (Göös, Pitassi, and Watson, 2015/2018).** There exists an explicit family of total Boolean functions $F_n : \{0, 1\}^n \times \{0, 1\}^n \to \{0, 1\}$ whose real communication matrices $M_{F_n}$ satisfy

$$
D(F_n) \ge \widetilde{\Omega}\!\left((\log_2 \operatorname{rank}_{\mathbb{R}}(M_{F_n}))^2\right),
$$

where $\widetilde{\Omega}$ suppresses polylogarithmic factors in $\log_2 \operatorname{rank}_{\mathbb{R}}(M_{F_n})$. That is, $D(F_n)$ is at least the square of $\log_2 \operatorname{rank}_{\mathbb{R}}(M_{F_n})$, up to polylogarithmic factors.

## Depends on

- [Deterministic communication complexity](comm-complexity.md)
- [Communication matrix](comm-matrix.md)

## Proof depends on

- [Göös–Pitassi–Watson: deterministic communication versus partition number](../../randomized-and-dag-like-lifting/gpw-partition-number.md)
- [Partition number and unambiguous certificate complexity](../../randomized-and-dag-like-lifting/partition-number.md)

## Expansion

This result is an immediate corollary of [the GPW partition-number lifting theorem](../../randomized-and-dag-like-lifting/gpw-partition-number.md), which gives an explicit family of total Boolean functions $F_n$ with $D(F_n) \ge \widetilde{\Omega}(\log^2 \chi_1(F_n))$ (where $\chi_1(F_n)$ is the minimum number of disjoint monochromatic $1$-rectangles partitioning $F_n^{-1}(1)$). Formalize the elementary matrix-rank inequality $\operatorname{rank}_{\mathbb{R}}(M_F) \le \chi_1(F)$: writing $M_F = \sum_{i=1}^{\chi_1(F)} R_i$ where each $R_i$ is the indicator matrix of a combinatorial $1$-rectangle (hence of real rank $1$) yields $\operatorname{rank}_{\mathbb{R}}(M_F) \le \chi_1(F)$ by subadditivity of rank, and substituting into [the GPW partition-number lifting theorem](../../randomized-and-dag-like-lifting/gpw-partition-number.md) yields $D(F_n) \ge \widetilde{\Omega}((\log_2 \operatorname{rank}_{\mathbb{R}}(M_{F_n}))^2)$.

## Background

- [The log-rank conjecture (open)](log-rank-conjecture.md)

## Sources

- M. Göös, T. Pitassi, and T. Watson, "Deterministic communication vs. partition number", *SIAM Journal on Computing* 47(6) (2018), 2435–2450 (conference version: *FOCS 2015*, 1077–1088).
