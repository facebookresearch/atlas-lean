# A smooth map induces a morphism of locally ringed spaces

Let $k$ be a nontrivially normed field. Let $M,N$ be topological spaces in its universe with charts and models with corners in normed $k$-vector spaces. Give each space its sheaf of smooth $k$-valued functions. Every smooth map $f:M\to N$ defines a morphism of these locally ringed spaces with underlying map $f$. It pulls back each local function $g$ by composition with $f$; at each $x\in M$ the induced homomorphism from the stalk at $f(x)$ to the stalk at $x$ is local (it reflects units).

Source: Mathlib, [`ChartedSpace.locallyRingedSpaceMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean#L164 "ChartedSpace.locallyRingedSpaceMap").
