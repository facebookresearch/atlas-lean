# Holomorphic functions on a compact connected complex manifold are constant

Let $E$ and $F$ be complex normed vector spaces, let $I$ be a model with corners on $E$ without boundary (its range is all of $E$), and let $M$ be a $C^1$ manifold over $\mathbb{C}$ modelled on $I$. Assume moreover that $M$ is compact and preconnected (it is not the union of two disjoint nonempty open sets; the empty space is allowed). If $f:M\to F$ is complex differentiable, in the manifold sense with respect to $I$ and the trivial model on $F$, at every point of $M$, then $f(a)=f(b)$ for all $a,b\in M$.

No Hausdorff assumption is made on $M$, and none of finite-dimensionality or completeness on $E$ or $F$.

## Sources

- Mathlib, [`MDifferentiable.apply_eq_of_compactSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Complex.lean#L163 "MDifferentiable.apply_eq_of_compactSpace").
