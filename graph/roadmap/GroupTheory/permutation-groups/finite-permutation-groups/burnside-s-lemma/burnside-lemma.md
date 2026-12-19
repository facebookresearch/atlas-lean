# Burnside's lemma: counting orbits by fixed points

Let a finite group $G$ [act](../../group-actions/group-action.md) on a set $X$ with finitely many [orbits](../../group-actions/orbit.md), such that for each $g \in G$ the set $\operatorname{Fix}_g(X) = \{x \in X : g \cdot x = x\}$ of [points fixed by $g$](../../group-actions/points-fixed-by-an-element.md) is finite. Let $N$ be the number of orbits. Then

$$
\sum_{g \in G} |\operatorname{Fix}_g(X)| = N \cdot |G|.
$$

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf, Theorem 3.29, p. 17, for a finite group acting on a finite set; the form above, with finitely many orbits and finite sets $\operatorname{Fix}_g(X)$ in place of a finite set $X$, is settled by the credited declaration.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L267 "MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group"), in `Mathlib.GroupTheory.GroupAction.Quotient`.
