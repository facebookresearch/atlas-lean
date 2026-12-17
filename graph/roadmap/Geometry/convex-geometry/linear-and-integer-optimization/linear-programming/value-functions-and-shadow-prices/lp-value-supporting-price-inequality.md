# Optimal dual solutions are supergradients of the LP value function

Let $A$ be a real $m \times n$ matrix and $c \in \mathbb{R}^n$, and for $d \in \mathbb{R}^m$ let $V(d)$ be the extended-real supremum of $c^{\mathsf T}x$ over $x \ge 0$ with $Ax \le d$, so that $V(d) = -\infty$ when the problem is infeasible. Suppose that at $d = b$ the problem is feasible and its objective is bounded above. If $y \ge 0$, $A^{\mathsf T}y \ge c$, and $y$ minimizes $b^{\mathsf T}y$ over the dual-feasible vectors, then $V(b') \le V(b) + y^{\mathsf T}(b' - b)$ for every $b' \in \mathbb{R}^m$. Vector inequalities are componentwise.

## Remarks

Boyd and Vandenberghe (§5.6.2, inequality (5.57), p. 250, applied to the minimization of $-c^{\mathsf T}x$) state it for $V(b) = \max\{c^{\mathsf T}x : Ax \le b,\ x \ge 0\}$ finite and $y$ an optimal dual solution at $b$, which is what the hypotheses say. So $y$ is a supergradient of the concave function $V$ at $b$. Differentiability of $V$ is treated separately.

## Background

- [Differentiability of the LP value function and shadow prices](differentiability-of-the-lp-value-function.md): the gradient statement at interior points.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, <https://web.stanford.edu/~boyd/cvxbook/>, §5.6.2, inequality (5.57), applied to the minimization of $-c^{\mathsf T}x$
