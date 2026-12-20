# Is there a strongly polynomial algorithm for general rational linear programming?

Is there one algorithm that, for every full-row-rank matrix $A\in\mathbb Q^{m\times n}$ and all $b\in\mathbb Q^m$, $c\in\mathbb Q^n$, solves

$$
\min\{c^{\mathsf T}x: Ax=b,\ x\ge 0\}
$$

in strongly polynomial time in the Turing model? The solver must return exact primal and dual optimal solutions, or correctly report primal infeasibility or unboundedness. Its number of elementary arithmetic operations and comparisons must be bounded by a polynomial in $m$ and $n$ alone, and the bit lengths of the numbers it computes must be bounded by a polynomial in the total input encoding length.

Dadush, Koh, Natura, Olver and Végh pose the general problem as open in the October 2026 version cited below. This is the question in that source, not a claim about its subsequent status.

## Depends on

- [Exact primal–dual optimization for rational linear programs](exact-primal-dual-lp-optimization.md)
- [Strongly polynomial computation on rational LP data](strongly-polynomial-computation-on-rational-lp-data.md)

## Proof depends on

None.

## Sources

- D. Dadush, Z. K. Koh, B. Natura, N. Olver and L. A. Végh, [*Solving Classes of Linear Programs with Strongly Polynomial Straight Line Complexity in Strongly Polynomial Time*](https://arxiv.org/abs/2610.26073v1), arXiv:2610.26073v1 (2026), §1, p. 1 (the question and the exact outputs), and §1.1, pp. 3–4 (the rational-input model).
- The same authors, [*A Strongly Polynomial Algorithm for Linear Programs with At Most Two Nonzero Entries per Row or Column*](https://doi.org/10.1145/3618260.3649764), STOC 2024, §§1, 1.3, pp. 1561 and 1564.
