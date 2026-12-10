# Charted quotient by a group action

Let a group $G$ act on a Hausdorff, locally compact space $M$ that is a charted space modelled on $H$. Suppose that each element of $G$ acts continuously and that the action is properly discontinuous and free (cancellative). Then the orbit space $M/G$, with the quotient topology, carries a charted-space structure modelled on the same $H$. Its charts are local inverses of the quotient map followed by charts of $M$.

## Idea

Under these hypotheses the quotient map $M\to M/G$ is a covering map, so it is a local homeomorphism. Each point of $M/G$ therefore has a neighbourhood that lifts homeomorphically to $M$, and composing such a lift with a chart of $M$ gives a chart of $M/G$.

For example, $\mathbb{Z}^n$ acting on $\mathbb{R}^n$ by translations gives the torus $\mathbb{R}^n/\mathbb{Z}^n$, with charts modelled on $\mathbb{R}^n$. This structure is only a charted space: whether the transition maps are smooth is a separate question.

## Statements

- [Charts on the quotient by a free properly discontinuous action](charts-on-a-quotient-by-a-group-action.md)

## In Mathlib

- [The same quotient chart construction for an action written additively](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Quotient.lean#L48 "AddAction.instChartedSpaceQuotient").

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Instances/Quotient.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Quotient.lean#L50 "MulAction.instChartedSpaceQuotient"), where the declaration of this card is stated.
