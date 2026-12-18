# Conformal changes of coordinates

Let $X$ be a real normed vector space. A function on $X$ is conformal at a point when it has a Fréchet derivative there equal to a nonzero real scalar times a linear isometry from $X$ into $X$. The conformal structure groupoid on $X$ consists of open partial homeomorphisms $e:U\to V$ such that $e$ is conformal at each point of $U$ and $e^{-1}$ is conformal at each point of $V$.

## Idea

The forward change of coordinates is tested on its domain and the reverse change on its image.

## Statements

- [The groupoid of locally conformal coordinate changes](the-groupoid-of-locally-conformal-coordinate-cha.md)
- [The conformality predicate on a subset](the-conformality-predicate-on-a-subset.md)

## Background

- [Pregroupoids](../pregroupoids/README.md)

## Sources

- Mathlib, [`conformalGroupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ConformalGroupoid.lean#L44 "conformalGroupoid").
- Mathlib, [`ConformalAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Conformal/NormedSpace.lean#L57 "ConformalAt") and [`IsConformalMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Conformal.lean#L50 "IsConformalMap").
