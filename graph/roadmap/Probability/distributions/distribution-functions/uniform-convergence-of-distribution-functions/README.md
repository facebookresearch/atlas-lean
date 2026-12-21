# Uniform convergence of distribution functions

If real random variables $X_n$ converge in distribution to $X_\infty$, that is, their distribution functions $F_n$
converge to the distribution function $F_\infty$ of $X_\infty$ at every continuity point of $F_\infty$, and $F_\infty$ is
continuous, then $F_n$ converges to $F_\infty$ uniformly on $\mathbb R$.

## Idea

Convergence in distribution asks for convergence one point at a time. When the limit is continuous, monotonicity makes it
uniform: by the intermediate value theorem there are points $x_1 < \dots < x_{k-1}$ with $F_\infty(x_j) = j/k$, and
between two consecutive points both $F_n$ and $F_\infty$ are nondecreasing, so $|F_n - F_\infty|$ there is at most its
largest value at the points plus $1/k$. Finitely many points converge together, which gives the uniform bound.

## Statements

- [Convergence to a continuous distribution function is uniform](convergence-to-a-continuous-distribution-function-is-uniform.md)

## Background

- [Properties of distribution functions](../properties-of-distribution-functions/README.md): monotonicity and the limits at $\pm\infty$ used in the proof
- [Convergence in distribution and bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/README.md): convergence in distribution
