# Category of smooth manifolds

Fix a model with corners $I:H\to E$, where $H$ is a topological space and $E$ is a normed vector space over a nontrivially normed field. Fix also a regularity order $n$: a nonnegative integer, $\infty$ (smooth), or $\omega$ (analytic). The objects are $C^n$ manifolds modelled on $I$, and the arrows are $C^n$ maps between them. Identity arrows are identity maps, and composition is composition of maps.

## Idea

To recognise an isomorphism, look at the map in both directions: the inverse must meet the same $C^n$ condition as the forward map. This is what a diffeomorphism records.

Source: Mathlib, [the correspondence with diffeomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Category/MfldCat/OfModel.lean#L156 "ModelWithCorners.MfldCat.isoEquivDiffeomorph").

## Statements

- [The category structure on fixed-model manifolds](category-structure.md)
- [The data of a fixed-model manifold](manifold-object.md)
- [The forgetful functor to topological spaces](forgetful-functor.md)
- [Manifold isomorphisms correspond to diffeomorphisms](isomorphisms-and-diffeomorphisms.md)

## Background

- [Charted space](../../../charts-atlases-and-structure-groupoids/charted-space/README.md)

## In Mathlib

- [Two arrows agree if their underlying maps of class $C^n$ agree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Category/MfldCat/OfModel.lean#L109 "ModelWithCorners.MfldCat.hom_ext").
