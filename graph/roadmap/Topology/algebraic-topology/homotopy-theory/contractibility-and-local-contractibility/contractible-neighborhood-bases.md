# A criterion for strong local contractibility

Let $X$ be a topological space and $I$ an index set. For each $x\in X$, let $I_x\subseteq I$ and let the sets $B_{x,i}\subseteq X$ for $i\in I_x$ form a neighborhood basis at $x$. This means that a set $U\subseteq X$ is a neighborhood of $x$ if and only if it contains some $B_{x,i}$ with $i\in I_x$.

Suppose that each $B_{x,i}$ with $i\in I_x$ is contractible in its subspace topology. Then $X$ is **strongly locally contractible**: at each point, the collection of all its contractible neighborhoods forms a neighborhood basis.

Here a neighborhood of $x$ contains an open set containing $x$. The basis elements need not themselves be open.

## Sources

- Mathlib, [`StronglyLocallyContractibleSpace.of_bases`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/LocallyContractible.lean#L105-L112) and the [definition of strong local contractibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/LocallyContractible.lean#L96-L99).
- Mathlib, [filter bases](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Bases/Basic.lean#L208-L219) and [neighborhoods](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Neighborhoods.lean#L64-L65).
