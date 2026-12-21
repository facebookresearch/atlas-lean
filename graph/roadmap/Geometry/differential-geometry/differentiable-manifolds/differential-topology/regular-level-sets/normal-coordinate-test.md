# Testing transversality in normal coordinates

Let $f:M\to N$ be a smooth map of finite-dimensional, Hausdorff, second-countable real smooth manifolds. The source may have smooth boundary. Let $S\subseteq N$ be a smooth embedded submanifold of codimension $c$, where $N$ and $S$ have no boundary. Fix $x\in M$ with $y=f(x)\in S$.

In a smooth chart on an open neighbourhood $V$ of $y$ that takes $S\cap V$ to the slice with last $c$ coordinates zero, write $p:V\to\mathbb R^c$ for those last coordinates. Put $g=p\circ f$ on $f^{-1}(V)$. Then

$$
f^{-1}(S)\cap f^{-1}(V)=g^{-1}(0),\qquad
\ker dg_x=(df_x)^{-1}(T_yS).
$$

The following conditions are equivalent:

- $f$ is transverse to $S$ at $x$.
- $x$ is a regular point of $g$, that is, $dg_x:T_xM\to\mathbb R^c$ is onto.

For $c=0$ the projection takes values in the zero space and both conditions hold.

## Depends on

- [Transversality to a submanifold](transversality-to-a-submanifold.md)
- [Regular points and regular values](regular-points-and-values.md)
- [Charts in the maximal atlas](../../smooth-structures/smooth-manifold/maximal-atlas-of-a-manifold.md)

## Proof depends on

- [The chain rule for the differential](../../derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)
- [Tangent spaces of constant-rank fibres](constant-rank-fibres.md)

## Sources

- Frédéric Paulin, *Groupes et géométries*, Paris-Saclay and Institut Polytechnique de Paris, 2026–27, Proposition 0.4, p. 12, proof (local defining submersion, its kernel and the image of the composite differential) (not read; unverified).
- Frédéric Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–07, Exercise E.72, p. 86, and solution, p. 92 (coordinate projection) (not read; unverified).
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the linear equivalence of tests and the kernel identity on the full tangent space: [`LinearMap.map_eq_top_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Basic.lean#L740-L742), [`LinearMap.range_comp` and `LinearMap.range_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Range.lean#L82-L92), [`LinearMap.ker_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Ker.lean#L83-L85).
