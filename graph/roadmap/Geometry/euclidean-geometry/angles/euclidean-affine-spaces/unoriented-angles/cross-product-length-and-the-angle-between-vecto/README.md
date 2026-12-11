# Cross-product length and the angle between vectors

For any two vectors in standard Euclidean three-space, the norm of their cross product is the product of their lengths and the sine of their unoriented angle. The identity includes zero vectors, with the angle then taken to be $\pi/2$.

## Idea

The formula separates the lengths of the two inputs from their relative direction: the two norms give the length factor and the sine carries the angle dependence.

Source: [Mathlib, `InnerProductGeometry.norm_ofLp_crossProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/CrossProduct.lean#L29 "InnerProductGeometry.norm_ofLp_crossProduct").

## Statements

- [The sine formula for the norm of a cross product](the-sine-formula-for-the-norm-of-a-cross-product.md)
- [The sine factor from inner products](the-sine-factor-from-inner-products.md) — Expresses the length–sine product using only inner products, in any dimension.

## Background

- [Angles between vectors](../angles-between-vectors/README.md)

## In Mathlib

- [The cross-product formula for coordinate triples with the Euclidean norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/CrossProduct.lean#L41 "InnerProductGeometry.norm_toLp_symm_crossProduct")
