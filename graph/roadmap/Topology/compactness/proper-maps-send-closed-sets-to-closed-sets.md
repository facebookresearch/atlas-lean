# Proper maps are closed

Let $p:X\to Y$ be a proper map of topological spaces. Then $p(C)$ is closed in $Y$ for each closed set $C\subseteq X$.

Here a proper map is continuous and lifts cluster points: for every filter $\mathcal F$ on $X$, each cluster point of its image filter is the image of a cluster point of $\mathcal F$.

## Sources

- Mathlib, [`IsProperMap.isClosedMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/Basic.lean#L91-L94) and [`IsProperMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/Basic.lean#L73-L81).
