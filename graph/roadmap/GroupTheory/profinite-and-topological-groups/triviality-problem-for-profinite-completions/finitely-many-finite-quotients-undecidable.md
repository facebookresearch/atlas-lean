# Having only finitely many finite quotients is undecidable for finitely presented groups

No algorithm decides, from a finite presentation of a group, whether the group has only finitely many finite quotient groups up to isomorphism.

A finite presentation $\langle A \mid R \rangle$ consists of a finite set $A$ of generators and a finite set $R$ of words in the generators and their inverses. Fix an encoding of finite presentations by natural numbers that is computable in both directions.

**Theorem (Bridson–Wilton).** The set of finite presentations $\langle A \mid R \rangle$ for which the presented group has, up to isomorphism, only finitely many finite quotient groups is not decidable.

Conventions: the trivial group counts as a finite quotient, so a group with no other finite quotient has only finitely many. A finitely generated group has only finitely many homomorphisms to a given finite group, so for the group of a finite presentation the condition also says that it has only finitely many normal subgroups of finite index.

## Expansion

A good expansion states:

- from a finite presentation of a group $G$ one computes a finite presentation of the free product $G \ast G$;
- if $G$ has no non-trivial finite quotient, neither has $G \ast G$;
- the free product of two non-trivial finite groups is infinite and residually finite, and an infinite residually finite group has finite quotients of
  arbitrarily large order;
- so $G \ast G$ has only finitely many finite quotients exactly when $G$ has no proper subgroup of finite index.

## Depends on

- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Having a proper finite-index subgroup is undecidable for finitely presented groups](proper-finite-index-subgroup-undecidable.md)
- [Free product of monoids and groups](../../free-groups/free-products/free-product.md)
- [Homomorphisms out of a presented group (von Dyck's theorem)](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- [The order of syllable reductions does not affect the reduced word](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/independence-of-syllable-reduction.md)
- [Free products of residually finite groups are residually finite](../../free-groups/free-products/free-product-residually-finite.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

The theorem is derived here from the linked result on proper subgroups of finite index. The first reference states it; the second is the source of the linked result.

- Mark Sapir, *Minsky machines and algorithmic problems*, in: Fields of Logic and Computation II, Lecture Notes in Computer Science 9300, Springer, 2015, pp. 273–292, https://doi.org/10.1007/978-3-319-23534-9_17; Theorem 6.6 of arXiv:1504.07736v1, which credits the theorem to Bridson and Wilton (not read; unverified).
- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), no. 2, 839–874, https://doi.org/10.1007/s00222-015-0578-8; Theorem A of arXiv:1401.2273v3 (not read; unverified).
