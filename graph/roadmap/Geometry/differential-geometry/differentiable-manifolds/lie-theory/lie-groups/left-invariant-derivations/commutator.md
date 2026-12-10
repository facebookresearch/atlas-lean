# The bracket of left-invariant derivations

Let $G$ be a monoid and a smooth manifold modelled with corners in a normed
space over a nontrivially normed field $k$. Assume multiplication on $G$ is
smooth. Write $A=C^\infty(G,k)$ for the algebra of smooth scalar functions,
and $L_g(h)=gh$ for left multiplication. A left-invariant derivation is a
$k$-linear operator $D:A\to A$ satisfying the product rule and
$D(u\circ L_g)(1)=(Du)(g)$ for all $u\in A$ and $g\in G$.

If $X$ and $Y$ are left-invariant derivations, their bracket acts on every
$f\in A$ by the commutator formula

$$
[X,Y](f)=X(Y(f))-Y(X(f)).
$$

Source: Mathlib, [`LeftInvariantDerivation.commutator_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LeftInvariantDerivation.lean#L238 "LeftInvariantDerivation.commutator_apply").
