# The integer-power test for a saturated subgroup

Let $H$ be a subgroup of a group $G$. Say $H$ is power-saturated if $g^m\in H$ implies $g\in H$ for every $g\in G$ and positive integer $m$. This is equivalent to the following test: for every integer $n$ and $g\in G$, if $g^n\in H$, then $n=0$ or $g\in H$.

Source: Mathlib, [Saturated, line 45](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Subgroup/Saturated.lean#L45 "Subgroup.saturated_iff_zpow").
