# Burnside's lemma

Let a finite group $G$ act on a set $X$. Suppose there are finitely many orbits, and for each $g\in G$ the set $\mathrm{Fix}(g)=\{x\in X:g\cdot x=x\}$ is finite. If $N$ is the number of orbits, then

$$
\sum_{g\in G}|\mathrm{Fix}(g)|=N\,|G|.
$$

## Idea

Count the pairs $(g,x)$ for which $g$ fixes $x$. Grouping them by $g$ gives the sum on the left. The fixed-point incidence bijection pairs them with an orbit and a group element, giving the product on the right.

Sources:

- Mathlib, [`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L267 "MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group").
- Mathlib, [`MulAction.sigmaFixedByEquivOrbitsProdGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L241 "MulAction.sigmaFixedByEquivOrbitsProdGroup").

## Statements

- [Burnside's lemma: counting orbits by fixed points](burnside-lemma.md)
- [The fixed-point incidence bijection](fixed-point-incidence-bijection.md) — the bijection used in the count, without any finiteness assumption.
