# Nonnegativity against a set under a bilinear pairing

Let $M$ and $N$ be semimodules over a partially ordered commutative semiring $R$, with $0\leq 1$, order-preserving addition and order-preserving multiplication by nonnegative scalars. Fix an $R$-bilinear pairing $p:M\times N\to R$. For a set $S\subseteq M$, its dual is the pointed cone in $N$ with underlying set

$$
S^{\vee_p}=\{y\in N: p(x,y)\geq 0\text{ for every }x\in S\}.
$$

The tests are vacuous for $S=\varnothing$.

Source: Mathlib, [`PointedCone.dual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Dual.lean#L49 "PointedCone.dual").
