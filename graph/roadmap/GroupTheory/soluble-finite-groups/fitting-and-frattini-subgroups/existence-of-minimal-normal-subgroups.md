# Existence of minimal normal subgroups inside a normal subgroup

Let $N$ be a nontrivial normal subgroup of a finite group $G$. Then $N$ contains a minimal normal subgroup $M$ of $G$. That is, $1 < M \le N$, $M$ is normal in $G$, and the only subgroups of $M$ normal in $G$ are the trivial subgroup and $M$ itself.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Minimal normal subgroups](../../periodic-and-locally-finite-groups/centralizer-dimension-of-locally-finite-groups/is-minimal-normal.md)

## Proof depends on

- [The powerset of a finite set is finite](../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/the-powerset-of-a-finite-set-is-finite/the-powerset-of-a-finite-set-is-finite.md)
- [Well-founded induction](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)

## Sources

- The Mathlib community, *mathlib4*, [`exists_minimal_le_of_wellFoundedLT`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Minimal.lean#L230-L234), specialized to the inclusion order on subgroups of $G$ and the predicate $P(H)$ that $H$ is normal in $G$ and $H \ne 1$. The finiteness and order instances are [`SetLike.instFinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/SetLike/Fintype.lean#L31-L32) and [`Finite.to_wellFoundedLT`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Card.lean#L449-L450).
