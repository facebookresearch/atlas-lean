# Chenciner–Montgomery figure-eight choreography

Three equal masses can chase one another around a single fixed figure-eight curve in the plane, each following the next with a delay of one third of the period. Chenciner and Montgomery proved the existence of this collision-free periodic solution by minimizing the Lagrangian action over a suitable class of symmetric loops.

Setting: the planar Newtonian three-body problem with equal masses $m_1 = m_2 = m_3 = 1$ and $G = 1$, centre of mass at the origin, Lagrangian $L = K + U$ with $K = \frac{1}{2}\sum_i|\dot q_i|^2$ and $U = \sum_{i< j}|q_i - q_j|^{-1}$; a fixed period $T>0$.

**Theorem (Chenciner–Montgomery 2000).** There is a $T$-periodic solution $q:\mathbb{R}\to(\mathbb{R}^2)^3$ without collisions, not a relative equilibrium, and a closed curve $\Gamma \subset \mathbb{R}^2$ shaped like a figure eight, such that

$$
q_1(t) = x(t), \qquad q_2(t) = x\left(t + \frac{T}{3}\right), \qquad q_3(t) = x\left(t + \frac{2T}{3}\right)
$$

for a $T$-periodic parametrization $x$ of $\Gamma$. The curve $\Gamma$ is symmetric with respect to both coordinate axes, the total angular momentum is zero, and the solution is obtained by extending, through the symmetry group of the problem, a minimizer of the action $\int_0^{T/12} L\,dt$ over paths joining the set of collinear Euler configurations with one body at the midpoint to the set of isosceles configurations.

## Depends on

- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Proof depends on

- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Expansion

1. Define the shape sphere of oriented triangles modulo rotation and scaling, with its Euler, Lagrange and collision points.
2. Pose the variational problem on paths of duration $T/12$ between the Euler and isosceles sets and prove existence of a minimizer by coercivity and lower semicontinuity of the action.
3. Prove that the minimizer has no collision, by comparing its action with an explicit lower bound for the action of any path reaching a binary collision.
4. Prove that the minimizer is a classical solution on its open interval, satisfying natural transversality conditions at its endpoints.
5. Reflect and rotate the arc by the dihedral and time-reversal symmetries to obtain a $T$-periodic solution, and verify the choreography and the figure-eight shape.

## Sources

- A. Chenciner and R. Montgomery, "A remarkable periodic solution of the three-body problem in the case of equal masses", Annals of Mathematics 152 (2000), 881–901, doi:10.2307/2661357.
