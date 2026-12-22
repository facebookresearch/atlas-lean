# Transport of a fixed-point set by a group element

Let a group $G$ act on a set $X$. For $g,h\in G$, write $\mathrm{Fix}(g)=\{x\in X:g\cdot x=x\}$. The image of $\mathrm{Fix}(g)$ under $x\mapsto h\cdot x$ equals $\mathrm{Fix}(hgh^{-1})$.

Source: Mathlib, [`MulAction.smul_fixedBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/FixedPoints.lean#L118 "MulAction.smul_fixedBy").
