# Contractible neighborhood bases give nullhomotopic inclusions

Let $X$ be a topological space. Suppose that at each point the neighborhoods that are contractible in their subspace topology form a neighborhood basis. A neighborhood of a point need only contain an open set about that point.

Then $X$ is locally contractible in the following sense. For every $x\in X$ and every neighborhood $U$ of $x$, there is a neighborhood $V$ of $x$ with $V\subseteq U$ such that the inclusion $V\hookrightarrow U$ is nullhomotopic. Explicitly, there are a point $u\in U$ and a continuous map $H:V\times[0,1]\to U$ with

$$
H(v,0)=v,\qquad H(v,1)=u\quad\text{for every }v\in V.
$$

## Sources

- Mathlib, [`StronglyLocallyContractibleSpace.locallyContractible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/LocallyContractible.lean#L171-L182), with the [two local conditions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/LocallyContractible.lean#L81-L99) and the [definition of a nullhomotopic map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Contractible.lean#L28-L30).
