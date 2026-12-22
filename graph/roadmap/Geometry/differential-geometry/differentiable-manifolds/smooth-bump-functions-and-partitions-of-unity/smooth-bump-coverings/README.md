# Smooth bump coverings

Let $M$ be a topological space charted on $H$, with a model with corners $I:H\to E$ in a finite-dimensional real normed vector space. For a subset $S\subseteq M$, a smooth bump covering indexed by a type $A$ assigns to each $i\in A$ a centre $c_i\in S$ and a manifold bump $b_i$ centred there. The sets $\{y:b_i(y)\ne0\}$ form a locally finite family in $M$: each point of $M$ has a neighbourhood meeting only finitely many of them. For each $x\in S$ there is an $i$ such that $b_i$ is identically one on a neighbourhood of $x$ in $M$.

## Idea

Two different requirements govern the family: only finitely many bumps are visible near a point, and at points of the set at least one of them stays equal to one nearby.

## Statements

- [A locally finite covering by centred bumps](a-locally-finite-covering-by-centred-bumps.md)
- [A bump covering subordinate to prescribed neighbourhoods](a-bump-covering-subordinate-to-prescribed-neighb.md)

## Background

- [Smooth bump function](../smooth-bump-function/README.md)

## Sources

- Mathlib, [`SmoothBumpCovering`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/PartitionOfUnity.lean#L105 "SmoothBumpCovering").
