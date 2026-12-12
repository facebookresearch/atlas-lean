# Right-triangle ratios for oriented angles

In an oriented Euclidean affine plane, let $A,B,C$ be points such that the turn from $BA$ to $BC$ is $+\pi/2$ modulo $2\pi$. The sine of the turn from $CB$ to $CA$ is the length of $AB$ divided by the length of $AC$.

## Idea

Look across from the vertex $C$: $AB$ is the opposite side and $AC$ is the hypotenuse. These are the two lengths in the sine ratio.

Source: Mathlib, [`EuclideanGeometry.sin_oangle_right_of_oangle_eq_pi_div_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/RightAngle.lean#L620 "EuclideanGeometry.sin_oangle_right_of_oangle_eq_pi_div_two").

## Statements

- [Sine at an acute vertex of an oriented right triangle](sine.md)
- [Cosine at an acute vertex of an oriented right triangle](cosine.md)
- [Tangent at an acute vertex of an oriented right triangle](tangent.md)

## Background

- [Oriented angles in the Euclidean plane](../oriented-angles-in-the-euclidean-plane/README.md)
