# Changing the target of a singular manifold

Let $X$ and $Y$ be topological spaces, and let $h:X\to Y$ be continuous. Fix $k\in\mathbb N\cup\{\infty,\omega\}$ and a model with corners $I$ in a finite-dimensional real normed vector space. A singular manifold on $X$ with this model and regularity consists of a compact, boundaryless $C^k$ manifold $M$ modelled on $I$ and a continuous map $f:M\to X$.

Changing target along $h$ gives the singular manifold $(M,h\circ f)$ on $Y$, with the same domain, atlas, regularity and model.

Source: Mathlib, [`SingularManifold.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Bordism.lean#L148 "SingularManifold.map").
