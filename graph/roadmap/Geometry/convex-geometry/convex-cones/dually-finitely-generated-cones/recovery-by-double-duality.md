# Double duality recovers a dually finitely generated cone

Let $M$ and $N$ be modules over a partially ordered commutative ring $R$, with $0\leq 1$, order-preserving addition and order-preserving multiplication by nonnegative scalars. Fix an $R$-bilinear pairing $p:M\times N\to R$. Suppose $C\subseteq N$ is a pointed cone cut out by a finite set $S\subseteq M$: its members are exactly the $y$ for which $p(s,y)\geq 0$ for every $s\in S$. Set $B=\{x\in M:p(x,z)\geq 0\text{ for all }z\in C\}$. Then the dual of $B$ is $C$ itself:

$$
\{y\in N:p(x,y)\geq 0\text{ for all }x\in B\}=C.
$$

Source: Mathlib, [`PointedCone.DualFG.dual_dual_flip`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/DualFinite.lean#L95 "PointedCone.DualFG.dual_dual_flip").
