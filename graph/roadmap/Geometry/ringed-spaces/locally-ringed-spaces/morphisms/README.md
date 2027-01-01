# Morphisms of locally ringed spaces

A morphism from a locally ringed space $X$ to another such space $Y$ consists of a continuous map $f:X\to Y$ and unital ring maps pulling sections over each open $V\subseteq Y$ back to sections over $f^{-1}(V)$. These maps commute with restriction. At each $x\in X$, the induced ring map from the stalk at $f(x)$ to the stalk at $x$ must reflect units.

## Idea

Points travel from $X$ to $Y$, but a section near the image point pulls back to one near the original point. Locality says a noninvertible germ cannot become invertible in passing to the source.

## Statements

- [The data of a morphism](morphism.md)
- [The germ of a pulled-back section](pullback-of-germs.md)
- [Stalk maps of a composite](stalk-map-of-composite.md)
- [Inverse image of a basic open set](preimage-of-basic-open.md)

## Background

- [Ringed spaces with local stalks](../ringed-spaces-with-local-stalks/README.md)

## In Mathlib

- [The induced map on stalks](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L105 "AlgebraicGeometry.LocallyRingedSpace.Hom.stalkMap")
- [Lifting an isomorphism of the underlying ringed spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L224 "AlgebraicGeometry.LocallyRingedSpace.isoOfSheafedSpaceIso")
