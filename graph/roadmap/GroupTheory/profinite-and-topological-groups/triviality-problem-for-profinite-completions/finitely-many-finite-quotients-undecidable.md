# Having only finitely many finite quotients is undecidable for finitely presented groups

No algorithm decides, from a finite presentation of a group, whether the group has only finitely many finite quotient groups up to isomorphism.

A finite presentation $\langle A \mid R \rangle$ consists of a finite set $A$ of generators and a finite set $R$ of words in the generators and their inverses. Fix an encoding of finite presentations by natural numbers that is computable in both directions.

**Theorem (Bridson–Wilton).** The set of finite presentations $\langle A \mid R \rangle$ for which the presented group has, up to isomorphism, only finitely many finite quotient groups is not decidable.

Conventions: the trivial group counts as a finite quotient, so a group with no other finite quotient has only finitely many. A finitely generated group has only finitely many homomorphisms to a given finite group, so for the group of a finite presentation the condition also says that it has only finitely many normal subgroups of finite index.

## Depends on

- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Having a proper finite-index subgroup is undecidable for finitely presented groups](proper-finite-index-subgroup-undecidable.md): no algorithm decides from a finite presentation whether the group has a proper subgroup of finite index, equivalently a non-trivial finite quotient.
- [Free product of monoids and groups](../../free-groups/free-products/free-product.md): the free product $G\ast G$ and its universal property: a pair of homomorphisms out of the factors extends uniquely (Mathlib, `Monoid.Coprod.lift`, `Monoid.Coprod.map`); the map $\pi\ast\pi:G\ast G\to Q\ast Q$ induced by a surjection $\pi:G\to Q$ restricts to $\pi$ on each copy (Mathlib, `Monoid.Coprod.map_comp_inl`, `Monoid.Coprod.map_comp_inr`), so its image contains both copies of $Q$ and it is onto. Mathlib has two models of a binary free product, `Monoid.Coprod` for two factors and `Monoid.CoprodI` for a family, here indexed by a two-element set; both have the coproduct universal property, so lifting the canonical maps of each into the other gives inverse isomorphisms between them, matching the two copies of $Q$.
- [Homomorphisms out of a presented group (von Dyck's theorem)](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md): homomorphisms out of a presented group, for the presentation of $G\ast G$ by the disjoint union of two copies of the generators and relators of $G$.
- [The order of syllable reductions does not affect the reduced word](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/independence-of-syllable-reduction.md), together with the normal form: the elements of a free product are in bijection with the reduced words (Mathlib, `Monoid.CoprodI.Word.equiv`), so distinct reduced words are distinct elements. For $1\ne a$ in the first and $1\ne b$ in the second copy of $Q$, the alternating word $(ab)^n$ is reduced, with $2n$ letters from alternating factors and none equal to $1$, so these words, of distinct lengths, give pairwise distinct elements and $Q\ast Q$ is infinite.
- [Free products of residually finite groups are residually finite](../../free-groups/free-products/free-product-residually-finite.md): $Q\ast Q$ is residually finite, as the finite group $Q$ is; so for each pair $x\ne y$ there is a homomorphism to a finite group not killing $x^{-1}y$, which separates $x$ and $y$.
- [The two factors generate their free product](../../free-groups/free-products/factors-generate-free-product.md): the two copies of $G$ generate $G\ast G$, so a homomorphism out of $G\ast G$ trivial on both copies is trivial.
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md): the image of a homomorphism to a finite group is a finite quotient.
- Finitely many homomorphisms $\phi_{x,y}$ into finite groups $F_{x,y}$, one for each pair, combine into one homomorphism into the product of the $F_{x,y}$, which is finite as a finite product of finite groups (Mathlib, `MonoidHom.pi`); each pair stays distinct in its own coordinate, so the combined map is injective on the chosen elements.
- [Natural cardinality under an injection](../../../SetTheory/finite-sets/cardinality-of-finite-sets/natural-cardinality-under-an-injection.md): the image, a finite group containing the $N+1$ distinct images, has at least $N+1$ elements.
- Computing the presentation of $G\ast G$: decode $\langle A\mid R\rangle$, tag each generator with $1$ and with $2$ to get two disjoint copies, rewrite each relator letter by letter into each copy, concatenate the two lists of relators and re-encode; mapping a list letter by letter and appending lists are primitive recursive, hence computable (Mathlib, `Primrec.list_map`, `Primrec.list_append`, `Primrec.to_comp`).
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): this computable map is a mapping reduction computed by a multi-stack machine.
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): decidability transfers back along the reduction.
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md): decidability of a set and of its complement are equivalent.

## Expansion

- Formalize the statement, derived here.

## Sources

The theorem is derived here from the linked result on proper subgroups of finite index. The first reference states it; the second is the source of the linked result.

- Mark Sapir, *Minsky machines and algorithmic problems*, in: Fields of Logic and Computation II, Lecture Notes in Computer Science 9300, Springer, 2015, pp. 273–292, https://doi.org/10.1007/978-3-319-23534-9_17; Theorem 6.6 of arXiv:1504.07736v1, which credits the theorem to Bridson and Wilton (not read; unverified).
- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), no. 2, 839–874, https://doi.org/10.1007/s00222-015-0578-8; Theorem A of arXiv:1401.2273v3 (not read; unverified).
