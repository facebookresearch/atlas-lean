# Diffeomorphism

Let $\mathbb{k}$ be a nontrivially normed field, $M$ a topological space charted with a model with corners $I$, $N$ one charted with a model with corners $J$ (on normed $\mathbb{k}$-vector spaces), and $n\in\mathbb{N}\cup\{\infty,\omega\}$. A $C^n$ diffeomorphism from $M$ to $N$ is a bijection $f:M\to N$ such that both $f$ and $f^{-1}$ are $C^n$ maps with respect to $I$ and $J$ on the whole space. Neither $M$ nor $N$ needs to be a $C^n$ manifold for the definition.

## Idea

Diffeomorphisms are the isomorphisms of differential geometry: two manifolds related by one are indistinguishable as $C^n$ manifolds. They can be inverted and composed, and the underlying bijection is a homeomorphism, so for $n=0$ one recovers homeomorphisms. Asking for a smooth bijection is not enough: $x\mapsto x^3$ on $\mathbb{R}$ is smooth and bijective, but its inverse is not differentiable at $0$. For $n\ne 0$ the differential at each point is a linear isomorphism between tangent spaces, which is how dimension and other first-order invariants are preserved.

## Statements

- [Diffeomorphism of class C^n](diffeomorphism-of-class-cn.md) — the definition.
- [Inverse of a diffeomorphism](inverse-of-a-diffeomorphism.md) — diffeomorphisms can be inverted.
- [Composition of diffeomorphisms](composition-of-diffeomorphisms.md) — diffeomorphisms can be composed.
- [A diffeomorphism is a homeomorphism](diffeomorphism-is-a-homeomorphism.md) — the underlying topological isomorphism.
- [Differential of a diffeomorphism is an isomorphism](differential-of-a-diffeomorphism.md) — the first-order consequence for $n\ne 0$.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Diffeomorph.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Diffeomorph.lean#L82 "Diffeomorph"), where the declarations of this card from that file are stated.
- Mathlib, [`Mathlib/Geometry/Manifold/LocalDiffeomorph.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalDiffeomorph.lean#L446 "Diffeomorph.mfderivToContinuousLinearEquiv"), where the declarations of this card from that file are stated.
