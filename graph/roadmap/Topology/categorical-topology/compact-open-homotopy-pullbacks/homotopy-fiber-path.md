# Homotopy Fiber Path

Let $f \colon X \to B$ be a morphism of `TopCat.{u}` and $b$ a point of $B$. The homotopy fiber $\mathrm{hofib}_b(f)$ is the [homotopy pullback](homotopy-pullback.md) of $f$ and the constant map from the one-point space to $B$ with value $b$ ([`TopCat.const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Basic.lean#L255 "TopCat.const")); up to the one-point coordinate, a point is a pair $(x, \gamma)$ with $x \in X$ and $\gamma$ a path in $B$ from $f(x)$ at time $0$ to $b$ at time $1$. The map $\mathrm{hofib}_b(f) \to PB$, $(x, \gamma) \mapsto \gamma$, to the [path object](path-object.md) is the [path projection](homotopy-pullback-path.md) of that homotopy pullback.

## Sources

- [`TopCat.homotopyFiberPath`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Category/TopCat/HomotopyPullback.lean#L280).
