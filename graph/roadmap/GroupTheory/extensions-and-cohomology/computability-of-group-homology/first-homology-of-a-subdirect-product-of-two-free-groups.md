# First homology of subdirect products in a product of two free groups

Let $F_1$ and $F_2$ be [free groups](../../free-groups/free-group.md) and let $G \le F_1 \times F_2$ be a subdirect product of their [direct product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), that is, a subgroup whose projections onto $F_1$ and onto $F_2$ are both surjective. Let $L_1$ be the normal subgroup of $F_1$ formed by the $u$ with $(u, 1) \in G$. Then

$$
H_1(G, \mathbb Z) \cong H_1(F_2, \mathbb Z) \oplus H_2(F_1/L_1, \mathbb Z) \oplus C,
$$

where $C$ is the kernel of the homomorphism $H_1(F_1, \mathbb Z) \to H_1(F_1/L_1, \mathbb Z)$ induced by the quotient map, so that $C$ is a free abelian group whose rank does not exceed the [rank](../../free-groups/reduced-words-and-normal-forms/free-group-rank.md) of $F_1$. Here $H_1$ is the [abelianization](../../commutators-and-engel-conditions/abelianization.md) and $H_2$ is the [second homology](../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md) with integer coefficients.

## Depends on

- [Group](../../group-basics/group.md)
- [Abelianization of a group](../../commutators-and-engel-conditions/abelianization.md)
- [The Schur multiplier of a group](../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md)
- [Free group](../../free-groups/free-group.md)
- [Rank of a free group](../../free-groups/reduced-words-and-normal-forms/free-group-rank.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)

## Proof depends on

- [Coinvariants of the kernel's first homology in a subdirect product](coinvariants-of-the-kernel-homology-in-a-subdirect-product.md)
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md)
- [A short exact sequence with projective last term splits](../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/short-exact-splitting-of-projective.md)
- [Modules with a basis are projective](../../../Algebra/modules/finite-presentations-of-modules/module-cat-projective-of-free.md)
- [Submodule of is Principal Ideal Ring](../../../RingTheory/modules/submodules-of-projective-modules-over-a-principa/submodule-of-is-principal-ideal-ring.md)
- [Abelianization of a presentation by exponent sums](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-relations-and-presentations-of-groups/finitely-presented-groups/one-relator-groups/abelianization-coordinates.md)

## Expansion

A good expansion adds pages for:

- the five-term exact sequence in integral homology of a group extension, from a source that settles it;
- the vanishing of $H_2(F, \mathbb Z)$ for every free group $F$, from a source that settles it;
- for every cardinal $\kappa$, that each basis of a subgroup of a free abelian group with a basis of cardinality $\kappa$ has cardinality at most $\kappa$;
- that the ring $\mathbb Z$ of integers is a principal ideal domain.

## Sources

- M. R. Bridson and C. F. Miller III, *Structure and finiteness properties of subdirect products of groups*, Proceedings of the London Mathematical Society (3) 98(3) (2009) 631–651, doi:10.1112/plms/pdn039 (not read; unverified); read in arXiv:0708.4331v1: Theorem A, p. 2; §1, p. 4; §3, Theorem 3.1 with its proof, p. 10, and Corollary 3.2, p. 11. <https://arxiv.org/abs/0708.4331v1>
