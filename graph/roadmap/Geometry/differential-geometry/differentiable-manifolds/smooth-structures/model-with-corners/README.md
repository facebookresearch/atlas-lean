# Model with corners

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$ and $H$ a topological space. A model with corners on $E$ with model space $H$ is a continuous map $I:H\to E$ together with a continuous map $I^{-1}:E\to H$ such that $I^{-1}(I(h))=h$ for all $h\in H$ and $I(I^{-1}(y))=y$ for all $y$ in its target set, which is the range $I(H)$; the range $I(H)$ must have nonempty interior in $E$, and must be convex over $\mathbb{R}$ when $\mathbb{k}$ is real or complex (its norm comes from a real-or-complex field structure, as for $\mathbb{R}$ and $\mathbb{C}$), while for every other field it must be all of $E$.

## Idea

Charts of a manifold with boundary or corners take values in a model space such as the closed half-space $H=\{x\in\mathbb{R}^d: x_d\ge 0\}$ or a closed quadrant, where one cannot directly differentiate. A model with corners records how $H$ sits inside a vector space $E$, here by the inclusion $I$, so that maps between charts can be read in $E$ and differentiated within the range $I(H)$. The inverse must be continuous on all of $E$; for the half-space one can take $(x',x_d)\mapsto(x',\max(x_d,0))$. Convexity and nonempty interior of the range are what make derivatives within $I(H)$ well behaved.

The simplest model is a normed space viewed as its own model, with $I$ the identity. A model is boundaryless when its range is all of $E$; such models give manifolds without boundary.

## Statements

- [Definition of a model with corners](definition-of-a-model-with-corners.md) — the definition.
- [A normed space as its own model](normed-space-as-its-own-model.md) — the model of manifolds without boundary modelled on a normed space.
- [Boundaryless model with corners](boundaryless-model-with-corners.md) — the models whose range is the whole space.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/IsManifold/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L164 "ModelWithCorners"), where the declarations of this card are stated.
