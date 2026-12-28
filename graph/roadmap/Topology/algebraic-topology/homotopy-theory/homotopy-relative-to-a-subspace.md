# Homotopy relative to a subspace

Let $X$ and $Y$ be topological spaces and $A\subseteq X$. Two continuous maps
$f,g\colon X\to Y$ are *homotopic relative to* $A$ if there is a continuous
map $H\colon [0,1]\times X\to Y$ such that $H(0,x)=f(x)$ and $H(1,x)=g(x)$
for every $x\in X$, and $H(t,a)=f(a)$ for every $a\in A$ and $t\in[0,1]$.

For the inclusion $j\colon A\to X$ and a continuous map $r\colon X\to A$
with $r\circ j=\mathrm{id}_A$, such a homotopy from $\mathrm{id}_X$ to
$j\circ r$ relative to $A$ is a *deformation retraction* of $X$ onto $A$.

## Sources

- Mathlib, [`ContinuousMap.HomotopyRel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Basic.lean#L541-L542) and [`ContinuousMap.HomotopicRel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Basic.lean#L629-L630).
- For the deformation retraction convention, see the conclusion of [the deformation retraction theorem for cofibrations](../../not-yet-classified/relative-homotopy-inverse/exists-deformation-retraction.md).
