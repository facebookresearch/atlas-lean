# Pullback preserves the Lie bracket

Let $\mathbb{K}$ be a nontrivially normed field, $E$ a complete normed space and $E'$ a normed space over $\mathbb{K}$. Call $\mathbb{K}$ real or complex when it is isomorphic to $\mathbb{R}$ or to $\mathbb{C}$ by a field isomorphism that preserves the norm. Let $M$ and $M'$ be manifolds modelled on models with corners $I$ on $E$ and $I'$ on $E'$, both of class $C^2$ if $\mathbb{K}$ is real or complex, and analytic ($C^\omega$) otherwise. Let $n$ be a natural number, $\infty$ or $\omega$, with $n\ge2$ if $\mathbb{K}$ is real or complex and $n=\omega$ otherwise.

Let $f:M\to M'$ be $C^n$ at a point $x_0\in M$, and let $V,W$ be vector fields on $M'$ that are differentiable at $f(x_0)$ as maps $y\mapsto(y,V(y))$ from $M'$ to $TM'$. Then

$$
\big(f^*[V,W]\big)(x_0)=[f^*V,f^*W](x_0),
$$

where $f^*$ is the pullback of vector fields, which is $0$ at points where the derivative of $f$ has no continuous linear inverse. No invertibility of the derivative of $f$ is assumed.

## Sources

- Mathlib, [`VectorField.mpullback_mlieBracket`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorField/LieBracket.lean#L906 "VectorField.mpullback_mlieBracket").
