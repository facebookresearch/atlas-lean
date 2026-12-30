# Closed range of a proper map

Let $X$ and $Y$ be topological spaces and let $f:X\to Y$ be proper in the [filter sense](properness-and-compact-inverse-images.md): $f$ is continuous and, for every filter $\mathcal F$ on $X$, each cluster point of the image filter is the image under $f$ of a cluster point of $\mathcal F$.

Then $f(X)$ is closed in $Y$. In this formulation neither space needs a separation or local compactness hypothesis.

## Sources

- Mathlib, [`IsProperMap.isClosed_range`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/Basic.lean#L286 "IsProperMap.isClosed_range").
