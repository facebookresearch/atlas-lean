# Affine maps

An affine map between affine spaces over the same ring is a map $f$ on points equipped with a linear map $L$ on translation modules. Translating any point by $v$ and then applying $f$ gives the translate of its image by $L(v)$.

## Idea

On a real affine line, the map that doubles a coordinate and then adds three sends a unit displacement to a displacement of two. The added three affects the image of a point but disappears when comparing two images.

## Statements

- [A map and its linear part](a-map-and-its-linear-part.md) (`AffineMap`)

## In Mathlib

- [`AffineMap.restrict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Restrict.lean#L40 "AffineMap.restrict"): restricting an affine map to a nonempty source subspace and a nonempty target subspace when the map sends the first into the second.
