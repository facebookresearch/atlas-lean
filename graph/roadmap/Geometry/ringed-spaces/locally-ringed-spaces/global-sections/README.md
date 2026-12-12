# Global sections of a locally ringed space

The global sections functor is contravariant from locally ringed spaces to commutative rings with identity. It assigns to $X$ the ring $\mathcal{O}_X(X)$ and to a morphism $f:X\to Y$ the pullback of sections defined on all of $Y$.

## Idea

A global section needs no choice of open neighbourhood. Its pullback is defined at every point of the source, while its value at a chosen point is obtained from its germ.

## Statements

- [The global sections functor](global-sections-functor.md)
- [The map on global sections](pullback-of-global-sections.md)
- [Evaluation of global sections](evaluation-of-global-sections.md)

## Background

- [Morphisms of locally ringed spaces](../morphisms/README.md)

## In Mathlib

- [The ring assigned to a space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L281 "AlgebraicGeometry.LocallyRingedSpace.Γ_obj_op")
