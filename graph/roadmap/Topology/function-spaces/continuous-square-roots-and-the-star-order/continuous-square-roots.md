# Continuous square roots

Let $R$ be a semiring, not necessarily with a unit, carrying a relation $\le$ and a topology. A continuous square root on $R$ is a chosen function $\sqrt{\cdot}:R\times R\to R$ that is continuous on the set of pairs $(a,b)$ with $a\le b$ and such that, for every such pair, $\sqrt{(a,b)}\ge 0$ and $b=a+\sqrt{(a,b)}\cdot\sqrt{(a,b)}$; its values at other pairs are not constrained.

## Sources

Source: Mathlib, [`ContinuousSqrt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StarOrdered.lean#L44 "ContinuousSqrt").
