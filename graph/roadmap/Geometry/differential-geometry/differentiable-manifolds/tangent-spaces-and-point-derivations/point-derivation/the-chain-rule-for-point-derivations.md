# The chain rule for point derivations

Let $M,N,Q$ be topological spaces with charts and models with corners in normed vector spaces over a common nontrivially normed field $k$. Let $f:M\to N$ and $g:N\to Q$ be bundled smooth maps. The differential $d f_x$ on point derivations sends $v$ at $x$ to the functional $h\mapsto v(h\circ f)$ on smooth $k$-valued functions at the image point. For every $x\in M$ one has equality of linear maps on point derivations:

$$d(g\circ f)_x=d g_{f(x)}\circ d f_x.$$

See also: [The differential acting on point derivations](../differential-smooth-map.md).

## Sources

- Mathlib, [`fdifferential_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/DerivationBundle.lean#L167 "fdifferential_comp").
- Mathlib, [`fdifferential_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/DerivationBundle.lean#L155 "fdifferential_apply").
