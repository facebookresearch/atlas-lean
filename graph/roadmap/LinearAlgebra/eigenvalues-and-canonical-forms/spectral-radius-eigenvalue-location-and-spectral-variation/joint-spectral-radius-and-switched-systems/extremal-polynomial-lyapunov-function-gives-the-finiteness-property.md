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

Two of these steps have pages of their own: [a switching trajectory that stays at Lyapunov level one](unit-level-switching-trajectory.md) for the first, and
[a compact invariant set forces a product to attain the unit joint spectral radius](compact-invariant-set-optimal-product.md) for the end of the third.

Theorem 6 of the source covers more than polynomials: there $V$ is a [piecewise algebraic Lyapunov function](piecewise-algebraic-lyapunov-function.md). In
that generality one still needs the bridge from a unit-level trajectory to a compact invariant set disjoint from the origin. First choose a recurrent
unit-level trajectory in the closure of the shift orbit of the given one, taken as a sequence of states and matrix indices; this closure is compact and
stays on level one because $\{V=1\}$ is compact. A tail of the given trajectory need not be recurrent: for the family $\{1,-1\}$ on $\mathbb R$ with
$V(x)=x^2$, use $-1$ at isolated times with strictly increasing gaps; no tail recurs. Then prove that the nested sets cut out by the associated
polynomial along the recurrent trajectory stabilize, and use the recurrence and stabilization to find a nonempty product that maps one such set into
itself. The proof cites Lagarias–Wang, Lemmas 3.2 and 3.3, for the recurrence and stabilization steps. The theorem's separate bound on the length of an
attaining product in terms of the dimension, family size, and degree of the associated polynomial is not needed for Corollary 1, on
[normalized shears](polynomial-lyapunov-degree-is-unbounded-for-normalized-shears.md).

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [Finiteness property of a matrix family](finiteness-property-of-a-matrix-family.md)

## Proof depends on

- [A switching trajectory that stays at Lyapunov level one](unit-level-switching-trajectory.md)
- [A compact invariant set forces a product to attain the unit joint spectral radius](compact-invariant-set-optimal-product.md)

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003); open version [arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §3, Theorem 6, of which this is the case of polynomial Lyapunov functions (not read; unverified).
