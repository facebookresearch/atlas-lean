# Power-saturated subgroups

Let $H$ be a subgroup of a group $G$. Say $H$ is power-saturated if $g^m\in H$ implies $g\in H$ for every $g\in G$ and positive integer $m$. This is equivalent to the following test: for every integer $n$ and $g\in G$, if $g^n\in H$, then $n=0$ or $g\in H$.

## Idea

Power saturation asks whether membership of a nonzero power detects membership of its base.

## Statements

- [The integer-power test for a saturated subgroup](the-integer-power-test-for-a-saturated-subgroup.md) — `Subgroup.saturated_iff_zpow`.

## In Mathlib

- [Power saturation for the underlying submonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Subgroup/Saturated.lean#L30 "Submonoid.PowSaturated")
