# Continuous square roots and the star order

Let $R$ be a semiring, not necessarily with a unit, carrying a relation $\le$ and a topology. A continuous square root on $R$ is a chosen function $\sqrt{\cdot}:R\times R\to R$ that is continuous on the set of pairs $(a,b)$ with $a\le b$ and such that, for every such pair, $\sqrt{(a,b)}\ge 0$ and $b=a+\sqrt{(a,b)}\cdot\sqrt{(a,b)}$; its values at other pairs are not constrained.

## Idea

In a star-ordered ring, $f\le g$ means that $g-f$ is a sum of elements $s^{\ast}s$. A continuous square root produces such an $s$ for continuous functions pointwise, which makes the continuous functions star-ordered.

## Statements

- [Continuous square roots (`ContinuousSqrt`)](continuous-square-roots.md)

## In Mathlib

- [The real and complex numbers have a continuous square root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/ContinuousSqrt.lean#L25 "instContinuousSqrtRCLike")
- [Continuous functions vanishing at zero inherit the star order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StarOrdered.lean#L78 "ContinuousMapZero.instStarOrderedRing")
