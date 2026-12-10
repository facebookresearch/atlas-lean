# Smooth section of a vector bundle

Let $M$ be a charted space with a model with corners $I$ on a normed space $E$ over a nontrivially normed field $k$, let $V\to M$ be a fibre bundle whose model fibre is a normed $k$-space $F$, and let $n\in\mathbb{N}\cup\{\infty,\omega\}$. A $C^n$ section of $V$ chooses $\sigma(x)\in V_x$ for every $x\in M$ so that the map $x\mapsto(x,\sigma(x))$ from $M$ to the total space is $C^n$. Here the total space is charted by trivializations followed by charts of $M$.

## Idea

A section picks a vector in each fibre, much as a vector field picks a tangent vector at each point. In a local trivialization a section becomes an ordinary function $U\to F$, and smoothness of the section means smoothness of these local functions.

A local frame on $U$ is a family of sections whose values form a basis of every fibre over $U$. Over $U$, any section can then be written as a combination of the frame with scalar coefficient functions.

On a $C^n$ real vector bundle over a Hausdorff σ-compact smooth manifold with a finite-dimensional model there are many global sections: every vector of every fibre is the value of a global $C^n$ section, which can be supported in any given neighbourhood of its point, and a section that agrees along a closed set, near each of its points, with a local $C^n$ section agrees on that set with a global $C^n$ section.

## Statements

- [Cⁿ section of a fibre bundle](cn-section-of-a-fibre-bundle.md)
- [Differentiability of a section in fibre coordinates](differentiability-in-fibre-coordinates.md)
- [Cⁿ local frame on a set](local-frame-on-a-set.md) — families of sections that give a basis of each fibre.
- [Every vector of a fibre is the value of a global section](exists-cont-mdiff-section-apply-eq.md) — on a $C^n$ real bundle over a Hausdorff σ-compact smooth manifold with a finite-dimensional model.
- [Such a section can be supported near the point](exists-cont-mdiff-section-apply-eq-of-me.md) — the same, with support in a given neighbourhood.
- [Extending a section from a closed set](exists-cont-mdiff-section-eq-on-of-is-cl.md) — a section that agrees along a closed set, near each of its points, with a local $C^n$ section agrees on that set with a global $C^n$ section.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L285 "ContMDiffSection").
- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/LocalFrame.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/LocalFrame.lean#L128 "IsLocalFrameOn").
