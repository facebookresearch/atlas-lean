# Differentiability of the LP value function and shadow prices

For $V(b) = \max\{c^{\mathsf T}x : Ax \le b, x \ge 0\}$, let $b$ lie in the interior of the set of right-hand sides where $V$ is finite. If $V$ is differentiable at $b$, then every optimal dual solution $y$ at $b$ equals $\nabla V(b)$, so the optimal dual solution is unique. That each optimal dual solution is a supergradient of $V$ at $b$ is stated on the page on optimal dual solutions as supergradients.

## Background

- [Optimal dual solutions are supergradients of the LP value function](lp-value-supporting-price-inequality.md): each optimal dual solution is a supergradient of $V$.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, <https://web.stanford.edu/~boyd/cvxbook/>, §5.6.3, formula (5.58)
