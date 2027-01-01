# Isomorphisms of fixed-model manifolds and diffeomorphisms

Fix a nontrivially normed field $k$, a model with corners $I:H\to E$ from a topological space into a normed $k$-space, and a regularity order $n$ (a nonnegative integer, $\infty$ for smoothness, or $\omega$ for analyticity). Let $M,N$ be $C^n$ manifolds for this same model, with carriers in the same universe. There is a bijection between isomorphisms $M\cong N$ in the category whose arrows are $C^n$ maps and $C^n$ diffeomorphisms $M\to N$. In one direction the forward and inverse arrows give a bijection of the underlying sets with both directions $C^n$; in the other direction those two functions become the arrows of a categorical isomorphism.

## Idea

The forward arrow alone is not enough. In the real smooth model the map $x\mapsto x^3$ is a smooth bijection, but its inverse is not differentiable at zero. It therefore gives neither side of the correspondence for $n=\infty$. A two-sided inverse *in the category* already supplies the missing regularity.

Source: Mathlib, [`ModelWithCorners.MfldCat.isoEquivDiffeomorph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Category/MfldCat/OfModel.lean#L156 "ModelWithCorners.MfldCat.isoEquivDiffeomorph").

## Statements

- [The bijection between isomorphisms and diffeomorphisms of class Cⁿ](statement.md)
- [The objects at fixed model and regularity](the-objects-at-fixed-model-and-regularity.md) — This specifies the common category in which the two arrows must be inverses.

## Background

- [Model with corners](../../../smooth-structures/model-with-corners/README.md)
- [Diffeomorphism](../../../diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/README.md)

## In Mathlib

- [`ModelWithCorners.MfldCat.hasForgetToTopCat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Category/MfldCat/OfModel.lean#L127 "ModelWithCorners.MfldCat.hasForgetToTopCat") — The forgetful functor keeps the underlying spaces and continuous maps.
