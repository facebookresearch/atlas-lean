# The full normalizer criterion for normality

For any subgroup $H$ of a group $G$, the normalizer $\{g\in G:gHg^{-1}=H\}$ equals $G$ if and only if $H$ is normal in $G$.

## Idea

Conjugation may rearrange elements inside a subgroup without sending any of them outside it. Normality asks for preservation of the set, not for each of its elements to be fixed.

## Statements

- [When a subgroup has the whole group as its normalizer](when-a-subgroup-has-the-whole-group-as-its-norma.md) — `Subgroup.normalizer_eq_top_iff`.
- [A one-sided test for normalizing a finite set](a-one-sided-test-for-normalizing-a-finite-set.md) — gives a one-sided membership test for the normalizer when the set under conjugation is finite.

## In Mathlib

- [Membership in the normalizer of a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Defs.lean#L671 "Subgroup.mem_set_normalizer_iff")
