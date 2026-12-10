# Cⁿ section of a fibre bundle

Let $k$ be a nontrivially normed field, $I$ a model with corners on a normed $k$-space $E$ with model space $H$, $M$ a charted space modelled on $H$ (not assumed to be a manifold), $F$ a normed $k$-space, and $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $V\to M$ be a fibre bundle with model fibre $F$, with given topologies on the total space and on each fibre. A $C^n$ section of $V$ consists of two things:

- a function $\sigma$ that assigns to each $x\in M$ an element $\sigma(x)\in V_x$;
- the condition that the map $x\mapsto(x,\sigma(x))$ from $M$ to the total space is $C^n$.

Smoothness is measured with the model $I$ on $M$ and the product of $I$ with the identity model with corners on $F$ on the total space, which is charted by trivializations followed by charts of $M$.

## Sources

- Mathlib, [`ContMDiffSection`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/ContMDiffSection.lean#L285 "ContMDiffSection").
