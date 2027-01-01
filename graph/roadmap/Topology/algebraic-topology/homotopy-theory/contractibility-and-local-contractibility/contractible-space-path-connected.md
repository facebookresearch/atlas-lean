# A contractible space is path-connected

Let $X$ be a [contractible](contractible-space.md) topological space. Then $X$ is [path-connected](../../../general-topology/connectedness/path-connected-space.md): it is nonempty, and for any $x,y \in X$ there is a continuous map $\gamma\colon [0,1] \to X$ with $\gamma(0)=x$ and $\gamma(1)=y$.

## Sources

- Mathlib, [`ContractibleSpace.instPathConnectedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Contractible.lean#L123-L126 "ContractibleSpace.instPathConnectedSpace").
