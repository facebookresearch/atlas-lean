# Continuous square roots and the star order

A semiring $R$ with an order and a topology has a continuous square root when there is a function sending each pair $(a,b)$ with $a\le b$ to some $s\ge 0$ with $b=a+s\cdot s$, continuous on the set of such pairs.

## Idea

In a star-ordered ring, $f\le g$ means that $g-f$ is a sum of elements $s^{\ast}s$. A continuous square root produces such an $s$ for continuous functions pointwise, which makes the continuous functions star-ordered.

## Statements

- [Continuous square roots (`ContinuousSqrt`)](continuous-square-roots.md)

## In Mathlib

- [The real and complex numbers have a continuous square root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/ContinuousSqrt.lean#L25 "instContinuousSqrtRCLike")
- [Continuous functions vanishing at zero inherit the star order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StarOrdered.lean#L78 "ContinuousMapZero.instStarOrderedRing")
