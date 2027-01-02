# The Diophantine problem stays undecidable in wreath products with abelian or finite base

For [finitely generated groups](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md) $K$ and $H$, write $K \wr H$ for their [restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md), with base group the finitely supported functions $H \to K$ and with $H$ acting by shifting. The *Diophantine problem* of a finitely generated group $G$ asks whether a given finite list of [equations](../equationally-noetherian-groups/solutions-2.md), with constants from $G$ written as words in a fixed finite generating set of $G$, can be satisfied by some assignment of elements of $G$ to its variables.

**Theorem (Kharlampovich and Miasnikov).** Let $H$ and $K$ be finitely generated groups such that the Diophantine problem of $H$ is not [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Then the Diophantine problem of $K \wr H$ is not decidable by a multi-stack machine in each of the following cases:

1. $K$ is abelian;
2. $K$ is finite and $H$ is torsion-free.

A system is a finite list of words over the generators, the variables and their inverses, and such lists are coded by natural numbers through a standard primitive-recursive coding; decidability refers to the set of codes of the solvable systems.

## Depends on

- [Group](../../group-basics/group.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [A restricted wreath product of finitely generated groups is finitely generated](restricted-wreath-product-of-finitely-generated-groups.md), so that the Diophantine problem of $K \wr H$ is defined
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [In a wreath product with abelian base, a nontrivial base element has the base group as centralizer](centralizer-of-a-base-element-in-a-wreath-product.md), for case 1.
- [Quotients by normal subgroups definable by equations are interpretable by equations](quotients-by-equationally-definable-normal-subgroups.md), for the quotient by the base group (Lemma 3, §3.1, pp. 6–7 of the source).
- [Interpretability by equations reduces one Diophantine problem to another](e-interpretation-reduces-the-diophantine-problem.md)
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for case 2.
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md), for case 2.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: §3.2, Theorem 3.1, pp. 7–8, stated there for groups $H$ and $K$ under the standing assumption of §3.2 that the structures are finitely generated.
