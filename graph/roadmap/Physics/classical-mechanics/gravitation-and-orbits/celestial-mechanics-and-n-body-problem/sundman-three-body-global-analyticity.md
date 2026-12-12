# Sundman's global analyticity theorem for the three-body problem

If the total angular momentum of three gravitating point masses is not zero, triple collision cannot occur, binary collisions can be regularized, and the whole motion for all real times is described by convergent power series in a single uniformizing variable. This gives a global analytic solution of the three-body problem, although the series converge far too slowly for practical use.

Setting: the Newtonian three-body problem in $\mathbb{R}^3$ with masses $m_1,m_2,m_3>0$, gravitational constant $G$, positions $q_i(t)$, centre of mass at rest at the origin, total angular momentum $C = \sum_i m_i\,q_i\times\dot q_i$; initial data at $t = 0$ without collision.

**Theorem (Sundman 1912).** Assume $C \neq 0$. Then:

1. The infimum over time of $\max_{i< j}|q_i - q_j|$ is positive; in particular there is no triple collision.
2. Every binary collision is an analytically regularizable singularity, so the motion extends uniquely to all $t \in \mathbb{R}$ as a function analytic in $t$ except at isolated binary-collision instants.
3. There exist a regularizing time $\tau$, with $dt/d\tau$ vanishing exactly at binary collisions, and $\delta>0$ such that the coordinates and $t$ are holomorphic in the strip $|\operatorname{Im}\tau| < \delta$; the positions and $t$ are given by power series in the variable $\sigma$ below, converging for $|\sigma| < 1$ and representing the motion for all real $t$:

    $$
    \sigma = \frac{e^{\pi\tau/(2\delta)} - 1}{e^{\pi\tau/(2\delta)} + 1}.
    $$

## Depends on

- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Proof depends on

- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Expansion

1. State the conserved quantities and the Lagrange–Jacobi identity for the moment of inertia $I = \sum_i m_i|q_i|^2$.
2. Prove Sundman's inequality bounding $|C|^2$ in terms of $I$, $\dot I$ and the kinetic energy, and deduce that total collapse is impossible when $C \neq 0$.
3. Prove that near a binary collision the remaining distances stay bounded below, and regularize the two-body collision by a Levi-Civita-type change of time and variables.
4. Construct $\tau$ and prove uniform lower bounds, along the real axis, on the radius of analyticity in $\tau$.
5. Map the strip conformally onto the unit disc and conclude convergence of the power series.

## Sources

- K. F. Sundman, "Mémoire sur le problème des trois corps", Acta Mathematica 36 (1912), 105–179. Exclusion of triple collision for nonzero angular momentum, regularization and the convergent series.
