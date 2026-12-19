# Clean decompositions relative to an ideal

Fix an ideal $I$ in a commutative ring $R$ with identity. The ring is **$I$-clean** if for every $a\in R$ one can choose $e\in R$ satisfying all three conditions

$$e^2=e,\qquad a-e\in R^\times,\qquad ae\in I.$$

The last condition concerns the product of $a$ itself with $e$.

## Depends on

- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideal.md)
- [Clean commutative ring](clean-decomposition.md)

## Proof depends on

None; this is a definition.

## Expansion

The [weak variant](weakly-ideal-clean.md) allows either sign in the unit condition while keeping the product condition unchanged. For the zero ideal, [both variants are equivalent to von Neumann regularity](zero-clean-von-neumann-regular.md). The remaining prerequisites are a local link to the definition of an idempotent element and the expansion of [Clean commutative ring](clean-decomposition.md).

## Related results

- [Idempotent element for a multiplication](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotent-element.md)
- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)

## Sources

- Wolf Iberkleid and Warren Wm. McGovern, [*Classes of Commutative Clean Rings*](https://www.numdam.org/item/AFST_2010_6_19_S1_101_0.pdf), Annales de la Faculté des Sciences de Toulouse, série 6, 19, special issue (2010), §2, first paragraph, p. 105.
