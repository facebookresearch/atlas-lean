# Covariant derivative

Let $M$ be a charted space with a model with corners $I$ on a normed space $E$ over a nontrivially normed field $k$, and let $V\to M$ be a fibre bundle whose model fibre is a normed $k$-space $F$ and whose fibres are topological vector spaces. A covariant derivative on $V$ sends each section $\sigma$ to continuous linear maps $(\nabla\sigma)(x):T_xM\to V_x$. At every point $x$, for sections $\sigma,\sigma'$ differentiable at $x$ and functions $g:M\to k$ differentiable at $x$, it satisfies $\nabla(\sigma+\sigma')(x)=\nabla\sigma(x)+\nabla\sigma'(x)$ and the Leibniz rule $\nabla(g\sigma)(x)(v)=g(x)\,\nabla\sigma(x)(v)+dg_x(v)\,\sigma(x)$. In the usual notation, $\nabla_X\sigma(x)=(\nabla\sigma)(x)(X(x))$.

## Idea

On $\mathbb{R}^n$ a vector-valued function is differentiated component by component. On a bundle there is no canonical way to compare fibres at nearby points, so "the derivative of a section" needs extra structure. A covariant derivative supplies it, subject to the two rules every derivative obeys: additivity and the Leibniz rule.

Covariant derivatives are not unique. Two of them have the same Leibniz term, so their difference is linear over functions in the section. Its value at $x$ therefore depends only on $\sigma(x)$, and it defines, for each $x$, a linear map from $V_x$ to linear maps $T_xM\to V_x$. Conversely, adding such a field of maps to a covariant derivative gives another one. The Levi-Civita connection of a Riemannian manifold is a covariant derivative on its tangent bundle.

## Statements

- [Covariant derivative on a vector bundle](covariant-derivative-on-a-vector-bundle.md)
- [Covariant derivative on a set](covariant-derivative-on-a-set.md) — the local version, with the axioms required only on a set.
- [Difference of two covariant derivatives](difference-of-two-covariant-derivatives.md) — two covariant derivatives differ by a tensor.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean#L366 "CovariantDerivative"), where the declarations of this card are stated.
