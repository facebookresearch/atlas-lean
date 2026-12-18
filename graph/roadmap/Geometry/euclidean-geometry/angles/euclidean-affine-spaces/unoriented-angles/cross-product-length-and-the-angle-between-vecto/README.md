# Cross-product length and the angle between vectors

Let $u,v$ be vectors in a real inner product space, and let $\theta$ be their unoriented angle, with value $\pi/2$ if either vector vanishes. The product of their lengths and $\sin\theta$ is

$$
\sqrt{\langle u,u\rangle\langle v,v\rangle-\langle u,v\rangle^2}.
$$

## Idea

The same quantity can be read from lengths and an angle, or from inner products alone. In Euclidean three-space, the [cross-product norm formula](../../../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/norm-cross.md) identifies it as the length of the cross product.

Sources:

- [Mathlib, `InnerProductGeometry.sin_angle_mul_norm_mul_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Basic.lean#L168 "InnerProductGeometry.sin_angle_mul_norm_mul_norm").
- [Mathlib, `InnerProductGeometry.norm_ofLp_crossProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/CrossProduct.lean#L29 "InnerProductGeometry.norm_ofLp_crossProduct").

## Statements

- [The sine factor from inner products](the-sine-factor-from-inner-products.md)

## Background

- [Angles between vectors](../angles-between-vectors/README.md)

## In Mathlib

- [The cross-product formula for coordinate triples with the Euclidean norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/CrossProduct.lean#L41 "InnerProductGeometry.norm_toLp_symm_crossProduct")
