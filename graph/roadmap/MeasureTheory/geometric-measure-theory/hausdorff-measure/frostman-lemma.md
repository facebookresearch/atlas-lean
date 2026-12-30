# Frostman's lemma for Borel sets

Let $A\subseteq\mathbb R^n$ be Borel, $n\ge 1$, and let $0\le s\le n$ be real.
Write $\mathcal H^s$ for $s$-dimensional Hausdorff measure and $\overline B(x,r)$ for a closed Euclidean ball.
Then $\mathcal H^s(A)>0$ if and only if there is a Borel measure $\mu$ on $\mathbb R^n$ with
$0<\mu(A)<\infty$, compact support contained in $A$, and

$$
\mu(\overline B(x,r))\le r^s\qquad(x\in\mathbb R^n,\ r>0).
$$

Here the support consists of the points whose every open neighborhood has positive mass.
For $s=0$ the bound on each ball is $1$.

## Depends on

- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../measures/measures-and-countable-additivity/measures/measure.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Hausdorff measure](d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Mass distribution principle for a diameter bound](mass-distribution-diameter-bound.md)

## Expansion

For the forward implication, supply the construction of a measure with the prescribed growth, including the passage from compact to Borel sets. For the reverse implication, handle sets of diameter zero when passing from closed balls to arbitrary covering sets.

## Sources

- P. Mattila, *Hausdorff dimension, projections, intersections, and Besicovitch sets*, survey, [arXiv:1712.09199v2](https://arxiv.org/abs/1712.09199v2) (2018), §2, p. 2, conventions before Theorem 2.1 and Theorem 2.1, (2.1).
