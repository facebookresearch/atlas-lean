# Pointwise dependence of tensorial operations

Let $k$ be a complete nontrivially normed field, $I$ a model with corners on a normed $k$-space $E$, and $M$ a charted space with model $I$. Let $V\to M$ be a topological vector bundle whose model fibre $F$ is a finite-dimensional normed $k$-space, and suppose $V$ is a $C^1$ vector bundle with respect to $I$. Let $A$ be a $k$-vector space, $x\in M$, and $\Phi$ a map from all sections of $V$ to $A$ that is tensorial at $x$: $\Phi(f\sigma)=f(x)\,\Phi(\sigma)$ whenever the function $f:M\to k$ and the section $\sigma$ are differentiable at $x$, and $\Phi(\sigma+\sigma')=\Phi(\sigma)+\Phi(\sigma')$ whenever $\sigma$ and $\sigma'$ are differentiable at $x$. If two sections differentiable at $x$ take the same value at $x$, then $\Phi$ takes the same value on them.

## Idea

Many operations on sections are linear over functions, or "tensorial"; examples are the difference of two covariant derivatives and the torsion of a connection. Such an operation cannot see how a section varies near $x$. In a local frame $e_1,\dots,e_r$ near $x$, the difference of two sections with the same value at $x$ is $\sum_i f_i e_i$ with coefficient functions vanishing at $x$, so tensoriality makes its image $\sum_i f_i(x)\,\Phi(e_i)=0$, once the frame and the coefficients are extended from a neighbourhood of $x$ to all of $M$. This is how an operation on sections becomes a map between fibres, that is, a tensor.

The same holds for maps from global $C^n$ sections of one real vector bundle to global $C^n$ sections of another that are linear over $C^n$ functions, on a Hausdorff smooth manifold with a finite-dimensional model, when the first bundle is $C^n$ with finite-dimensional fibres. Bump functions first show that such a map is local: sections that agree near $x$ have images that agree at $x$.

## Statements

- [A tensorial operation depends only on the value at the point](tensorial-operation-depends-on-value.md) — the main statement.
- [Operators on global sections depend only on the value at the point](map-apply-eq-of-apply-eq.md) — the same conclusion for maps of global $C^n$ sections that are linear over $C^n$ functions, on a Hausdorff smooth manifold with a finite-dimensional model.
- [Such operators send a section vanishing at a point to one vanishing there](map-apply-eq-zero-of-apply-eq-zero.md) — the step from which the previous statement follows.
- [Such operators are local](map-apply-eq-of-eventually-eq.md) — sections that agree near a point have images that agree at it.

## Sources

- Mathlib, [`TensorialAt.pointwise`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tensoriality.lean#L133 "TensorialAt.pointwise").
