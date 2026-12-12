# Conformal maps preserve angles

Let $f$ be a map between real inner product spaces with real Fréchet derivative $L$ at $x$. If $f$ is conformal at $x$, meaning that some real Fréchet derivative of $f$ at $x$ is a nonzero real multiple of a linear isometry into the target, then $L$ preserves the unoriented angle between any two input vectors, including zero vectors. Here, as in Mathlib, the angle between a zero vector and any vector is $\pi/2$.

## Idea

At a point, the derivative tells us where the two input vectors go. The angle to compare is the one between these two derivative images, not between the images of three separated points.

Source: [Mathlib, `InnerProductGeometry.ConformalAt.preserves_angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Conformal.lean#L33 "InnerProductGeometry.ConformalAt.preserves_angle").

## Statements

- [The derivative of a conformal map preserves angles](the-derivative-of-a-conformal-map-preserves-angles.md)
- [Angle preservation by conformal linear maps](angle-preservation-by-conformal-linear-maps.md)

## Background

- [Angles between vectors](../angles-between-vectors/README.md)
