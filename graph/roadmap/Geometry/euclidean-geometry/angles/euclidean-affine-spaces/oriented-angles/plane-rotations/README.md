# Plane rotations

Choose an orientation of a two-dimensional real inner product space. For an angle $\theta$ modulo $2\pi$, rotation is the linear isometry of the plane onto itself that takes each vector $v$ to $(\cos\theta)v+(\sin\theta)Jv$, where $J$ is the positive quarter-turn.

## Idea

Picture $v$ and its quarter-turned copy $Jv$ as two arrows. The cosine weights the first arrow and the sine weights the second in their sum.

Source: Mathlib, [`Orientation.rotation_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Rotation.lean#L84 "Orientation.rotation_apply").

## Statements

- [Rotation through a prescribed angle](rotation-through-an-angle.md)
- [Successive rotations add their angles](composition.md)
- [The turn from a vector to its rotated image](angle-with-image.md)
- [The determinant of a plane rotation](determinant.md)
