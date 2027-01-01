# Explicit Matrix Rigidity (Valiant's Rigid Matrix Problem)

It is open whether there is an explicit family of $n \times n$ matrices over $\mathbb{F}_2$, or over $\mathbb{C}$, that stay far from every matrix of rank at most $n/\log\log n$, needing at least $n^{1+\delta}$ changed entries for a constant $\delta > 0$; random matrices have this property, and Valiant showed that rigidity at rank proportional to $n$ would give lower bounds for linear circuits.

For a field $F$, a matrix $M \in F^{n \times n}$ and an integer $0 \le r \le n$, let $R_M(r)$ be the least number of entries of $M$ that must be changed to obtain a matrix of rank at most $r$. A family $(M_n)$ is explicit when the entries of $M_n$ are computable by a deterministic algorithm in time polynomial in $n$ (for $F = \mathbb{C}$, as exact algebraic numbers).

**Question.** For $F = \mathbb{F}_2$ (and separately $F = \mathbb{C}$), is there an explicit family $(M_n)$ and a constant $\delta > 0$ with

$$R_{M_n}\left(\frac{n}{\log\log n}\right) \ge n^{1+\delta} \quad \text{for all sufficiently large } n\,?$$

Here $n/\log\log n$ is rounded down and logarithms are base $2$. Valiant's stronger target asks for $R_{M_n}(\varepsilon n) \ge n^{1+\delta}$ with constants $\varepsilon, \delta > 0$; that version implies the one above, since $R_M(r)$ is non-increasing in $r$. For every $r$, $R_M(r) \le (n-r)^2$, and over $\mathbb{F}_2$ a random matrix has $R_M(r) = \Omega((n-r)^2/\log n)$ for $r$ up to a constant fraction of $n$.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A positive answer is an explicit family with a proof of the bound. The circuit consequence in the source is for the rank-proportional target: by Valiant, an explicit family with $R_{M_n}(\varepsilon n) \ge n^{1+\delta}$ for constants $\varepsilon, \delta > 0$ gives linear maps $x \mapsto M_n x$ with no circuits of size $O(n)$ and depth $O(\log n)$ made of linear gates only. That is the linear-circuit version of [Valiant's challenge](../../circuit-complexity/circuit-lower-bounds-by-failure-frequency/open-conjectures/valiant-log-depth-linear-size-circuit-challeng.md); it says nothing about unrestricted Boolean circuits. A negative answer would show that every explicit family is non-rigid at this rank, which the cited sources do not suggest.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The classical bound for explicit matrices is $R_M(r) = \Omega\left(\frac{n^2}{r}\log\frac{n}{r}\right)$ for $\log^2 n \le r \le n/2$ (Friedman; Shokrollahi, Spielman and Stemann), only $\Omega(n \log\log n \cdot \log\log\log n)$ at $r = n/\log\log n$. Alman and Williams show that Walsh-Hadamard matrices are not rigid enough for Valiant's purposes, and Alman and Chen construct rigid matrices in polynomial time with an $\mathsf{NP}$ oracle, for infinitely many $n$ and for ranks far below $n/\log\log n$.

## Sources

- L. G. Valiant, "Graph-theoretic arguments in low-level complexity", *MFCS 1977*, LNCS 53, 162-176, [doi:10.1007/3-540-08353-7_135](https://doi.org/10.1007/3-540-08353-7_135).
- S. V. Lokam, "Complexity lower bounds using linear algebra", *Foundations and Trends in Theoretical Computer Science* 4(1-2) (2009) 1-155, [doi:10.1561/0400000011](https://doi.org/10.1561/0400000011).
- M. A. Shokrollahi, D. A. Spielman, V. Stemann, "A remark on matrix rigidity", *Information Processing Letters* (1997), [doi:10.1016/S0020-0190(97)00190-7](https://doi.org/10.1016/S0020-0190(97)00190-7).
- J. Alman, R. Williams, "Probabilistic rank and matrix rigidity", *STOC 2017*, 641-652, [doi:10.1145/3055399.3055484](https://doi.org/10.1145/3055399.3055484).
- J. Alman, L. Chen, "Efficient construction of rigid matrices using an NP oracle", *FOCS 2019*, 1034-1055, [doi:10.1109/FOCS.2019.00067](https://doi.org/10.1109/FOCS.2019.00067).
