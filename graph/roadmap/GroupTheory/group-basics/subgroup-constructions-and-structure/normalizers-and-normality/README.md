# Normalizers and normality

For any subgroup $H$ of a group $G$, the normalizer $\{g\in G:gHg^{-1}=H\}$ equals $G$ if and only if $H$ is normal in $G$.

## Idea

The normalizer describes where conjugation preserves a set. For a subgroup, normality asks whether this holds throughout the ambient group.

## Statements

- [When a subgroup has the whole group as its normalizer](when-a-subgroup-has-the-whole-group-as-its-norma.md) — `Subgroup.normalizer_eq_top_iff`.
- [A one-sided test for normalizing a finite set](a-one-sided-test-for-normalizing-a-finite-set.md)

## In Mathlib

- [Membership in the normalizer of a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Defs.lean#L671 "Subgroup.mem_set_normalizer_iff")
