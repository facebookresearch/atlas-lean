# Discrete subgroups of topological groups

Let $H$ and $K$ be subgroups of a Hausdorff topological group, each with its subspace topology. If $H\cap K$ has finite index in both, then $H$ is discrete if and only if $K$ is discrete.

## Idea

The intersection gives a common test subgroup. In either group it has only finitely many cosets: if it is discrete, it is closed, hence open by finite index. Isolating its identity then isolates the identity in the larger subgroup too.

## Statements

- [Commensurable subgroups are discrete together (`Subgroup.Commensurable.discreteTopology_iff`)](discreteness-and-commensurability.md)
- [Commutator mem of mem closure](commutator-mem-of-mem-closure.md) — Passes a commutator condition from generators to the subgroup, the algebraic step in the near-identity application.
- [A height argument for nilpotency](is-nilpotent-of-commutator-mem-of-lt.md) — Turns descent of commutator heights on a finite generating set into nilpotence.
- [Norm inv sub one le](norm-inv-sub-one-le.md) — Bounds inversion near the identity, an input to the commutator estimates for discrete groups of units.
- [Norm commutator sub one le of norm sub one le](norm-commutator-sub-one-le-of-norm-sub-o.md) — Controls how far a commutator of two nearby units can lie from the identity.
- [Commutators contract near `1`](norm-commutator-sub-one-lt-min.md) — Provides the strict decrease needed in the height argument for units.
- [Is Compact set Of norm sub one le](is-compact-set-of-norm-sub-one-le.md) — Supplies a compact region in which one can test discreteness of a subgroup of units.
- [Finite set Of norm sub one lt](finite-set-of-norm-sub-one-lt.md) — Turns discreteness into finiteness of the nearby units needed for the descent argument.
- [Zassenhaus neighbourhoods in a proper normed ring](is-nilpotent-closure-of-norm-sub-one-lt.md) — Uses discreteness of a subgroup generated near the identity to deduce nilpotence in a proper normed ring.
- [Zassenhaus neighbourhoods in `GL n ℂ`](is-nilpotent-closure-of-frobenius-norm-s.md) — Specializes the near-identity nilpotence test to complex matrices with the Frobenius norm.
- [Zassenhaus neighbourhood of the identity in `GL n ℂ`](exists-mem-nhds-one-is-nilpotent-closure.md) — Packages the matrix estimate as a neighbourhood valid for every discrete subgroup generated there.

## In Mathlib

- [Integer multiples of a real number meet compact sets in finite sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/ZMultiples.lean#L72 "AddSubgroup.tendsto_zmultiples_subtype_cofinite")
