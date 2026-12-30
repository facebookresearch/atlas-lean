# A fixed submonoid of Z wr (Z x Z) with undecidable membership

The wreath product $\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ contains a fixed finitely generated submonoid whose membership problem is undecidable, although finitely generated metabelian groups have decidable subgroup membership problem.

Let $\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ be the restricted wreath product, the semidirect product of the group of finitely supported functions $\mathbb{Z}^2 \to \mathbb{Z}$ with $\mathbb{Z}^2$ acting by translation; it is a finitely generated metabelian group. There is a fixed finitely generated submonoid $N$ of $\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ such that the membership problem for $N$ within $\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ is undecidable; in particular its submonoid membership problem is undecidable (Corollary 5 of the source).

## Depends on

- [Membership problem for a subset of a finitely generated group](membership-problem-for-a-subset.md)
- [Submonoid membership problem](submonoid-membership-problem.md)
- [Group](../../../group-basics/group.md)
- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [The least submonoid containing a set](../../../semigroups-and-monoids/submonoids-and-subsemigroups/submonoids/the-least-submonoid-containing-a-set.md), for generation of $N$
- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Restricted wreath product](../../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Metabelian groups](../../../../Geometry/geometric-group-theory/finite-permutation-approximations/permutation-stability/metabelian.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A group is metabelian exactly when it has an abelian normal subgroup with abelian quotient](../../../soluble-finite-groups/derived-series-and-solvability/metabelian-exactly-when-an-abelian-extension-of-an-abelian-group.md)
- [Finite words describe a generated submonoid](../../../semigroups-and-monoids/submonoids-and-subsemigroups/submonoids/finite-words-describe-a-generated-submonoid.md), for products of the generators, including the empty product
- [Subset Membership many One Reducible](../subset-membership-many-one-reducible.md), for word translation with only the target evaluation surjective
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Signed Evaluation of List](../signed-evaluation-of-list.md), for agreement of monoid and group evaluation on signed words
- [Signed Evaluation surjective](../signed-evaluation-surjective.md), for generation as a monoid by the signed alphabet
- [Fixed generators](../fixed-generators.md), for the restriction of a uniform submonoid membership test to a fixed generator list

## Expansion

- **Subsemimodule membership (Theorem 4).** Existence of a finite-rank free $\mathbb{Z}[\mathbb{Z}^2]$-module with a fixed finitely generated subsemimodule of undecidable membership. The subsemimodule consists of all finite sums of translates of its generators, with repetitions and the empty sum allowed.
- **Semidirect product transfer (Proposition 2).** Let $G$ be a finitely generated group and $M$ a finitely generated $\mathbb{Z}[G]$-module. If a fixed finitely generated subsemimodule $P \subseteq M$ has undecidable membership, then $P \rtimes G$ is a finitely generated submonoid of $M \rtimes G$ with undecidable membership.
- **Wreath product embedding.** An embedding of $M \rtimes \mathbb{Z}^2$ in $\mathbb{Z} \wr \mathbb{Z}^2$ for every finite-rank free $\mathbb{Z}[\mathbb{Z}^2]$-module $M$.
- **Submodule membership.** Decidability of membership in finitely generated submodules of free $\mathbb{Z}[\mathbb{Z}^2]$-modules.
- **Subgroup membership (Romanovskii).** Decidability of the subgroup membership problem in every finitely generated metabelian group.

## Sources

- M. Lohrey and B. Steinberg, "Tilings and submonoids of metabelian groups", Theory of Computing Systems 48 (2011), no. 2, 411–427, https://doi.org/10.1007/s00224-010-9264-9; read in arXiv:0903.0648v1 (Proposition 2, Theorem 4 and Corollary 5 in Section 2 of arXiv:0903.0648v1; the llncs class numbers all statements with one counter).
