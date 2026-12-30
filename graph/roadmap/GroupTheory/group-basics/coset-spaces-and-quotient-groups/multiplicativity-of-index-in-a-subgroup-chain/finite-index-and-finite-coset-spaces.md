# Finite index and finite coset spaces

Let $H$ be a subgroup of a group $G$, and let $G/H$ be the set of left cosets of $H$ in $G$. As in [Index of a subgroup](../../cosets-index-and-normality/subgroup-index.md), write $[G:H]$ for the number of such cosets when there are finitely many and for $0$ otherwise.

Then $H$ has finite index in $G$, meaning $[G:H] \ne 0$, if and only if $G/H$ is finite. Neither $G$ nor $H$ is assumed finite, and $H$ need not be normal.

## Sources

- Mathlib, [`Subgroup.finiteIndex_iff_finite_quotient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L768-L769) in `Mathlib.GroupTheory.Index`, with the [finite index convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L676-L681).
