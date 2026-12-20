# Locally ringed spaces

A locally ringed space consists of a topological space $X$ and a sheaf $\mathcal O_X$ of commutative rings with identity such that, at each $x\in X$, the stalk $\mathcal O_{X,x}$ has a unique maximal ideal. When $X$ is empty there are no stalks to test.

## Idea

The stalk is the ring of germs of sections near a point. The locality condition is imposed on that ring of germs, not on the ring of sections over every open set. A [scheme](../../../../AlgebraicGeometry/schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md) is a locally ringed space with the additional requirement of affine charts.

## Statements

- [A sheaf of commutative rings with local stalks (`AlgebraicGeometry.LocallyRingedSpace`)](a-sheaf-of-commutative-rings-with-local-stalks.md)

## In Mathlib

- [A morphism has a continuous map of spaces and a pullback of sections inducing local homomorphisms on stalks](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L81 "AlgebraicGeometry.LocallyRingedSpace.Hom")
- [A morphism induces a homomorphism from the stalk at the image point to the stalk at the source point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L105 "AlgebraicGeometry.LocallyRingedSpace.Hom.stalkMap")
- [The coproduct of a small family of locally ringed spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/HasColimits.lean#L64 "AlgebraicGeometry.LocallyRingedSpace.coproduct")
- [Quotienting the stalk by its unique maximal ideal gives the residue field at the point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/ResidueField.lean#L43 "AlgebraicGeometry.LocallyRingedSpace.residueField")
