# A choice of compact exhaustion

Let $X$ be a topological space in which every point has a compact neighborhood. Suppose $X$ is a countable union of compact subsets. Choose a sequence $(K_j)_{j\ge 0}$ of compact subsets of $X$ satisfying

$$
K_j\subseteq\operatorname{int}_X K_{j+1}\quad(j\ge 0),
\qquad \bigcup_{j\ge 0} K_j=X.
$$

Here the interior is taken in $X$. No separation or nonemptiness assumption is imposed.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [compact neighborhoods](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L313-L315), [countable compact covering](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/SigmaCompact.lean#L155-L161), [`CompactExhaustion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/SigmaCompact.lean#L322-L332) and [`CompactExhaustion.choice`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/SigmaCompact.lean#L417-L429).
