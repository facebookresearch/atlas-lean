# Gluing presheafed spaces

Let $C$ be a category with all small limits. For a small family of $C$-valued presheafed spaces with gluing data along open immersions, the canonical map from each piece to the glued space is an open immersion. It identifies the piece with an open subspace and preserves the presheaf there up to isomorphism.

## Idea

An overlap has two descriptions, one in each neighbouring piece. The transition map tells the gluing which descriptions to identify. After gluing, the pieces cover the space, and looking inside one piece recovers its original presheaf.

## Statements

- [Each piece maps by an open immersion](open-immersions.md) — the topology and presheaf on each embedded piece.
- [Gluing data for presheafed spaces](gluing-data.md) — the overlap maps and the compatibility on triples.
- [The pieces cover the glued space](cover.md) — joint surjectivity on points.

## Background

- [Presheafed spaces and their morphisms](../presheafed-spaces-and-their-morphisms/README.md)

## In Mathlib

- [Recovering an overlap as the pullback of its two pieces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace/Gluing.lean#L502 "AlgebraicGeometry.PresheafedSpace.GlueData.vPullbackConeIsLimit").
