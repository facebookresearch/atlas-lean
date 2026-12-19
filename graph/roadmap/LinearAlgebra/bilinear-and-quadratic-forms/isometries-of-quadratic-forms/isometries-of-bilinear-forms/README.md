# Isometries of bilinear forms

For modules over a commutative semiring equipped with bilinear forms $B_1,B_2$, an isometry is a linear map $T$ between the modules satisfying $B_2(Tx,Ty)=B_1(x,y)$ for every pair of source vectors.

## Idea

Preserving a degenerate form does not by itself force a bijection. The equivalence version separately requires an invertible underlying linear map.

## Statements

- [A linear map preserving all pairings](a-linear-map-preserving-all-pairings.md)

## In Mathlib

- [`LinearMap.BilinForm.IsometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/IsometryEquiv.lean#L39 "LinearMap.BilinForm.IsometryEquiv"): Bundling the linear equivalence when the isometry is invertible.
