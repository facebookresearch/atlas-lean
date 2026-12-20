# Contractibility and local contractibility

A continuous map $f:X\to Y$ between topological spaces is nullhomotopic when there is a point $y\in Y$ and a continuous deformation $H:[0,1]\times X\to Y$ with $H(0,x)=f(x)$ and $H(1,x)=y$ for every $x\in X$. No base point is required to stay fixed.

## Idea

The space in which the deformation takes place matters: a circle cannot shrink to a point inside itself, but its inclusion into the disk can. Local contractibility applies this distinction to inclusions of small neighbourhoods into larger ones.

## Statements

- [Nullhomotopic map (`ContinuousMap.Nullhomotopic`)](nullhomotopic-map.md)
- [Contractible space](contractible-space.md) — Specializes nullhomotopy to the identity map of a space.
- [The cone $CX = (X \times \[0,1\])/(X \times \{0\})$ on a nonempty topological space $X$ is contractible](cone-contractible.md) — Provides a contraction example by shrinking a cone to its vertex.

## In Mathlib

- [Local contractibility via nullhomotopic neighbourhood inclusions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/LocallyContractible.lean#L81 "LocallyContractibleSpace")
