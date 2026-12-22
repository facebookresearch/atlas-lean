# Path-connected space

A topological space $X$ is *path-connected* if it is nonempty and for every pair of points $x,y \in X$ there is a [path](../../algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md) from $x$ to $y$, that is, a continuous map $\gamma \colon [0,1] \to X$ with $\gamma(0)=x$ and $\gamma(1)=y$.

## Sources

- The mathlib Community, *mathlib4*, [`PathConnectedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/PathConnected.lean#L577-L581), [`Joined`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/PathConnected.lean#L62-L63) and [`Path`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Path.lean#L60-L64).
