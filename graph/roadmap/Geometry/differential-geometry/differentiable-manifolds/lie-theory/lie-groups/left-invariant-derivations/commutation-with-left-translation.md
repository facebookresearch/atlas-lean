# Left translation commutes with a left-invariant derivation

Let $G$ be a monoid and a smooth manifold modelled with corners in a normed
space over a nontrivially normed field $k$. Assume multiplication on $G$ is
smooth. Write $A=C^\infty(G,k)$ for the algebra of smooth scalar functions,
and $L_g(h)=gh$ for left multiplication. A left-invariant derivation is a
$k$-linear operator $D:A\to A$ satisfying the product rule and
$D(u\circ L_g)(1)=(Du)(g)$ for all $u\in A$ and $g\in G$.

For every left-invariant derivation $X$, every $f\in A$ and every $g\in G$,
the following equality holds as functions on $G$:

$$
(Xf)\circ L_g=X(f\circ L_g).
$$

Source: Mathlib, [`LeftInvariantDerivation.comp_L`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean#L212 "LeftInvariantDerivation.comp_L").
