# Exact primal–dual optimization for rational linear programs

Let $A\in\mathbb Q^{m\times n}$ have rank $m$, and let $b\in\mathbb Q^m$ and $c\in\mathbb Q^n$. The primal and dual problems are

$$
\min\{c^{\mathsf T}x:Ax=b,\ x\ge 0\},\qquad
\max\{b^{\mathsf T}y:A^{\mathsf T}y+s=c,\ s\ge 0\}.
$$

Here $x,s\in\mathbb R^n$ and $y\in\mathbb R^m$; the inequalities are coordinatewise, and $y$ is unrestricted in sign. An exact solver must report infeasibility if no primal feasible $x$ exists, and unboundedness if the primal objective is unbounded below on its nonempty feasible set. Otherwise it must return a primal minimizer $x$ and a dual maximizer $(y,s)$, not just an approximation to the optimal value. This specifies the output, without a running-time bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Dadush, Z. K. Koh, B. Natura, N. Olver and L. A. Végh, [*A Strongly Polynomial Algorithm for Linear Programs with At Most Two Nonzero Entries per Row or Column*](https://doi.org/10.1145/3618260.3649764), STOC 2024, §1, p. 1561, formulation (LP) and the solver specification immediately following it; §1.3 for rational input.
- The same authors, [*Solving Classes of Linear Programs with Strongly Polynomial Straight Line Complexity in Strongly Polynomial Time*](https://arxiv.org/abs/2610.26073v1), arXiv:2610.26073v1 (2026), §§1–1.1, formulation $\mathrm{LP}(A,b,c)$ and the Turing model.
