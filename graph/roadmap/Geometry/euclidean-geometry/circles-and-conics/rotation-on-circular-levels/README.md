# Rotation on circular levels

Fix $b\ge 0$. Let $F$ be a smooth diffeomorphism of $U=\{x\in\mathbb R^2:|x|>b\}$ onto itself that preserves $|x|^2$. Suppose a smooth positive function $\mu$ on $U$ satisfies $\mu(F(x))=\det(DF(x))\,\mu(x)$ throughout $U$. On each circle of radius $R>b$ centered at the origin, a homeomorphism to the unit circle turns $F$ into a rotation. Both the homeomorphism and the angle may depend on $R$.

## Idea

Picture a hand traveling around the circle with angular speed $2\mu(x)$ at the point $x$. Mark the dial at equal intervals of travel time rather than at equal distances. On this dial, $F$ advances the hand by the same fraction of a turn from every starting point on that circle.

## Statements

- [A rotation criterion on circular level sets](rotation-criterion.md)
- [A Jacobian multiplier and the tangent field of a first integral](multiplier-and-tangent-field.md)
- [Commutation with the flow of a preserved vector field](commutation-with-the-flow.md)
- [Circular orbits of a positive multiple of the rotation field](circular-orbits.md)
- [Elapsed time as a rotation coordinate on a periodic orbit](rotation-on-a-periodic-orbit.md)

## In Mathlib

- [The two-by-two determinant formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L834 "Matrix.det_fin_two")
- [Every point of the unit circle has an angular parameter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L169 "Circle.exp_surjective")
- [A homeomorphism from time modulo a nonzero period to the unit circle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L435 "AddCircle.homeomorphCircle")

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §3.4, Theorem 6, p. 10, and §4, pp. 11–12.
- A. Cima, A. Gasull and V. Mañosa, [*Studying discrete dynamical systems through differential equations*](https://arxiv.org/abs/math/0702121v2), *Journal of Differential Equations* 244 (2008), 630–648, arXiv v2, Theorem 1(b), p. 4, and its proof, pp. 12–13.
