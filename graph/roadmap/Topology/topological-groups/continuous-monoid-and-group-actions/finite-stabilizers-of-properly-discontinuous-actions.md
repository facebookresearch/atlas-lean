# Properly discontinuous actions have finite point stabilizers

Let a group $G$ act on a topological space $X$. Assume the action is properly discontinuous: for any compact sets $K,L \subseteq X$, only finitely many $g \in G$ satisfy $gK \cap L \ne \varnothing$, where $gK = \{g \cdot y : y \in K\}$.

For every $x \in X$, the stabilizer $\{g \in G : g \cdot x = x\}$ is a finite subset of $G$. No topology on $G$ or continuity of the action is required. If $X$ is empty, there is no point to test.

## Sources

- Mathlib, [`ProperlyDiscontinuousSMul.finite_stabilizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ConstMulAction.lean#L600-L602) and the [definition of proper discontinuity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ConstMulAction.lean#L533-L537) in `Mathlib.Topology.Algebra.ConstMulAction`.
