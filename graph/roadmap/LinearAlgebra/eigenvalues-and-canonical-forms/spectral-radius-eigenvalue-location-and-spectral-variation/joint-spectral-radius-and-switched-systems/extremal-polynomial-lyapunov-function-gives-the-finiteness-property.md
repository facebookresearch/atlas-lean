# An extremal polynomial Lyapunov function gives the finiteness property

Let $\Sigma = \{A_1, \dots, A_m\}$ be a nonempty finite family of real $n\times n$ matrices, $n \ge 1$, with
[joint spectral radius](joint-spectral-radius-of-a-finite-matrix-family.md) $\rho = \rho(\Sigma) > 0$. Suppose that $V$ is a positive definite
homogeneous polynomial on $\mathbb{R}^n$ of positive even degree $2e$ such that

$$V(A_i x) \le \rho^{2e}\, V(x) \qquad (1 \le i \le m,\ x \in \mathbb{R}^n).$$

Then $\Sigma$ has the [finiteness property](finiteness-property-of-a-matrix-family.md): some product $P$ of $k \ge 1$ matrices of $\Sigma$
satisfies $\rho(P) = \rho^k$.

Such a $V$ is an extremal polynomial Lyapunov function of $\Sigma$: its inequality is not strict, and the scale is the joint spectral radius itself.

## Expansion

This node is still to be broken down. A good expansion states and links:

- after division of the matrices by $\rho$, the nonempty compact sets $K_k$ of points $x$ with $V(x) = 1$ from which some product of $k$ matrices keeps
  $V$ equal to $1$ at every step, nonempty because otherwise $\rho < 1$;
- the fact that the $K_k$ are real algebraic sets that decrease, so that they are equal from some index on, by the descending chain condition for
  algebraic sets;
- a cycle among the irreducible components of the limit set, which gives a product $P$ that maps a nonempty compact subset of $\{V = 1\}$ into itself,
  so that $\rho(P) \ge 1$.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [Finiteness property of a matrix family](finiteness-property-of-a-matrix-family.md)

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003); open version [arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §3, Theorem 6, of which this is the case of polynomial Lyapunov functions (not read; unverified).
