# Cartesian position commutators on polynomial Gaussians

In units $\hbar=1$, let $\mathcal D$ consist of the functions $\psi(x)=P(x)e^{-|x|^2/2}$ on $\mathbb R^3$ with $P$ a complex polynomial. Let $x_k$ also denote multiplication by the $k$th coordinate, and for each cyclic permutation $(j,b,c)$ of $(1,2,3)$ set

$$
L_j=-i(x_b\partial_{x_c}-x_c\partial_{x_b}),\qquad i^2=-1.
$$

For $j,k\in\{1,2,3\}$ and every $\psi\in\mathcal D$, the commutator $[A,B]=AB-BA$ satisfies

$$
[L_j,x_k]\psi=i\sum_{h=1}^3\varepsilon_{jkh} x_h\psi.
$$

Here $\varepsilon_{jkh}$ is zero for repeated indices, $1$ for cyclic permutations of $(1,2,3)$ and $-1$ for the other permutations. The identity is pointwise on the smooth representatives; it is not an assertion about arbitrary square-integrable functions.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)

## Proof depends on

- [Orbital components preserve the degree bound](orbital-components-preserve-the-degree-bound.md): each component acts within $\mathcal D$.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): apply to the real and imaginary parts after multiplying by a coordinate.

## Expansion

Check the source for the orientation of the cross product and the choice of units. Distinguish the repeated index from the two off-diagonal cases.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014). The calculation is in the contributing change.
