# A set is contained in its double dual cone

Let $M$ and $N$ be semimodules over a partially ordered commutative semiring $R$, with $0\leq 1$, order-preserving addition and order-preserving multiplication by nonnegative scalars. Fix an $R$-bilinear pairing $p:M\times N\to R$. For any $S\subseteq M$, form $D=\{y\in N:p(s,y)\geq 0\text{ for all }s\in S\}$. Then $S$ is contained in the dual of $D$ for the reversed pairing: each $x\in S$ satisfies $p(x,y)\geq 0$ for every $y\in D$.

Source: Mathlib, [`PointedCone.subset_dual_dual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Dual.lean#L88 "PointedCone.subset_dual_dual").
