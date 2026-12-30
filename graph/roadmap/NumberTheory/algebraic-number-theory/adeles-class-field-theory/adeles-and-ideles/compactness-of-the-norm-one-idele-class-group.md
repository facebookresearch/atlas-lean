# Compactness of the norm-one idele class group

Let $K$ be a number field, $\mathbb{I}_K$ its [topological idele group](topological-idele-group.md) and $\mathbb{I}_K^1$ the subgroup of [norm-one ideles](norm-one-ideles.md) with the
subspace topology. Then:

1. there is a compact set $T \subseteq \mathbb{I}_K^1$ with $\mathbb{I}_K^1 = K^\times T$;
2. the [norm-one idele class group](norm-one-idele-class-group.md) $C_K^1 = \mathbb{I}_K^1 / K^\times$, with the quotient topology, is a compact Hausdorff group.

## Depends on

- [Topological idele group](topological-idele-group.md)
- [Norm-one ideles](norm-one-ideles.md)
- [Norm-one idele class group](norm-one-idele-class-group.md)

## Proof depends on

- [Haar measure of the adeles scales by the adelic norm](haar-measure-scaling-by-the-adelic-norm.md), for the multiplication by a norm-one idele and for compact sets of large measure
- [A fundamental box for the principal adeles](../adelic-groups-and-measures/adelic-fundamental-domain.md), for a Borel set of finite measure that represents every class modulo $K$ exactly once
- [Compactness of the completed ring of integers](is-compact-adic-completion-integers.md), for the finite measure of that box
- [The norm-one ideles are a closed subspace of the adeles](norm-one-ideles-are-closed-in-the-adeles.md), for the compactness of $T$ in the idele topology
- [Adelic norm](adelic-norm.md)
- [Principal ideles have norm one](principal-ideles-le-norm-one-ideles.md)
- [The principal ideles are discrete](principal-ideles-discrete.md), for the Hausdorff property in 2

The proof also uses three facts of Mathlib. Blichfeldt's theorem, `MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd`, says for a countable group with a fundamental domain that a measurable set of larger measure has two distinct points congruent modulo the group; it is applied to $K$ acting on $\mathbb{A}_K$ by translation. A discrete subgroup of a Hausdorff topological group is closed, `Subgroup.isClosed_of_discreteTopology`. The quotient of a topological group by a closed normal subgroup is Hausdorff.

## Expansion

The steps are listed under Proof depends on. It remains to compare the statement with the source below.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, 4.4 of Chapter V, for the compactness (not read; unverified). The form
  given here and its proof are derived here.
