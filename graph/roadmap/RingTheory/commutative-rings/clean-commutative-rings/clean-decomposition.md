# Clean commutative ring

A commutative ring $R$ with identity is **clean** if, given any $a\in R$, one can choose $e,u\in R$ with

$$a=e+u,\qquad e^2=e,\qquad u\in R^\times.$$

Here $R^\times$ is the set of invertible elements of $R$.

## Depends on

- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None; this is a definition.

## Expansion


The remaining prerequisite is the definition of an idempotent element.

[Local rings are clean](local-rings-are-clean.md), so clean decompositions exist in the localizations of a commutative ring at its maximal ideals. The [local–global solvability theorem](clean-ring-local-global-solvability.md) shows that, over an algebra of a clean ring, a finite polynomial system has a solution in the algebra if it has a solution after localization at every maximal ideal of the base ring.

## Related results

- [Idempotent element for a multiplication](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotent-element.md)
- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../ideals-and-ideal-operations/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)

## Sources

- Wolf Iberkleid and Warren Wm. McGovern, [*Classes of Commutative Clean Rings*](https://www.numdam.org/item/AFST_2010_6_19_S1_101_0.pdf), Annales de la Faculté des Sciences de Toulouse, série 6, 19, special issue (2010), §1, p. 101, opening definition.
- François Couchot, [*Indecomposable modules and Gelfand rings*](https://arxiv.org/pdf/math/0510068v2), *Communications in Algebra* **35** (2007), no. 1, 231–241, DOI `10.1080/00927870601041615`. Locators in arXiv:math/0510068v2: §1, p. 2, paragraph preceding Theorem 1.1.
