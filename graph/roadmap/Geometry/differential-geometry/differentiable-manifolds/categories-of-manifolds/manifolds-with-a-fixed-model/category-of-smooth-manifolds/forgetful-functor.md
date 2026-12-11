# The forgetful functor to topological spaces

Let $I:H\to E$ be a model with corners, where $H$ is a topological space and $E$ is a normed vector space over a nontrivially normed field. Fix an order $n$, finite (including zero), smooth ($\infty$), or analytic ($\omega$).

There is a functor from the category of $C^n$ manifolds modelled on $I$ and $C^n$ maps to the category of topological spaces and continuous maps. It sends a manifold to its underlying space with its given topology, and a $C^n$ map to the same function regarded as a continuous map. Following this functor by the forgetful functor to sets gives the same functor as forgetting the manifold structure directly to sets.

Source: Mathlib, [the forgetful functor from manifolds to spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Category/MfldCat/OfModel.lean#L127 "ModelWithCorners.MfldCat.hasForgetToTopCat").
