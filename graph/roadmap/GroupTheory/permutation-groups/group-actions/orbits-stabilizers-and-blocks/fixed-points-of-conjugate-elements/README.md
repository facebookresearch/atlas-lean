# Fixed points of conjugate elements

Let a group $G$ act on a set $X$. For $g,h\in G$, write $\mathrm{Fix}(g)=\{x\in X:g\cdot x=x\}$. The image of $\mathrm{Fix}(g)$ under $x\mapsto h\cdot x$ equals $\mathrm{Fix}(hgh^{-1})$.

## Idea

If $g$ fixes $x$, then $hgh^{-1}$ fixes $h\cdot x$: the inverse move first returns to $x$, where $g$ does nothing. The same reasoning with $h^{-1}$ recovers the original fixed point.

Source: Mathlib, [`MulAction.smul_fixedBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/FixedPoints.lean#L118 "MulAction.smul_fixedBy").

## Statements

- [Transport of a fixed-point set by a group element](transport-of-fixed-points.md)
