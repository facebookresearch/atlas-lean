# A subgroup of finite index contains a normal subgroup of finite index

Let $G$ be a [group](../../group-basics/group.md) and let $H$ be a [subgroup](../../group-basics/subgroup.md) of $G$ of finite [index](../../group-basics/cosets-index-and-normality/subgroup-index.md). Then $G$ has a [normal subgroup](../../group-basics/normal-subgroup.md) $N$ of finite index with $N \subseteq H$.

## Depends on

- [Group](../../group-basics/group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Index of a subgroup](../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [A group action is a homomorphism to the symmetric group](action-as-homomorphism-to-symmetric-group.md)
- [The kernel of a homomorphism from a group is a normal subgroup](../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md)
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md)

## Remarks

Mathlib states the finite-index part of the form with $N$ the [normal core](../../group-basics/cosets-index-and-normality/normal-core.md) of $H$: [`Subgroup.finiteIndex_normalCore`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L902 "Subgroup.finiteIndex_normalCore") says that the normal core of a subgroup of finite index has finite index. Mathlib's `Subgroup.normalCore_eq_ker` (in `Mathlib.GroupTheory.GroupAction.Quotient`) identifies the normal core of $H$ with the [kernel of the action of $G$ on the left cosets of $H$](kernel-of-action-on-cosets-is-normal-core.md).

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Theorem 6.8(i) and its proof, p. 25.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the finite-index part of the form with the normal core: [`Subgroup.finiteIndex_normalCore`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L902 "Subgroup.finiteIndex_normalCore"), in `Mathlib.GroupTheory.Index`.
