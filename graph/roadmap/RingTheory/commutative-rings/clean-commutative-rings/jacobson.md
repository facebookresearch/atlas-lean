# Clean decompositions relative to the Jacobson radical

Let $R$ be a commutative ring with identity, let $J$ be its Jacobson radical and write $B=R/J$. The ring $R$ is $J$-clean if and only if both of the following conditions hold:

1. $B$ is von Neumann regular: for each $b\in B$ there is a $c\in B$ for which $b=b^2c$.
2. Every idempotent of $B$ is the residue class of an idempotent of $R$.

## Depends on

- [Jacobson radical of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Clean decompositions relative to an ideal](relative.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Units characterization of the Jacobson radical of a commutative ring](../ideals-and-ideal-operations/jacobson-radical-unit-characterization.md)
- [Quotient ring of a commutative ring by an ideal](../ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Units characterization of the Jacobson radical of a commutative ring](../ideals-and-ideal-operations/jacobson-radical-unit-characterization.md)
- [Quotient ring of a commutative ring by an ideal](../ideals-and-ideal-operations/quotient-ring.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Zero-ideal cleanness characterizes von Neumann regular rings](zero-clean-von-neumann-regular.md)
- [Lifting an idempotent by complementing a Jacobson-clean witness](jacobson-clean-idempotent-lift.md)

## Expansion

In the forward direction, a $J$-clean decomposition reduces to a zero-ideal clean decomposition in $R/J$, so the zero-ideal criterion gives regularity. For an idempotent class $a+J$, the lifting lemma takes the complement of a $J$-clean witness for $a$. The reverse direction uses the assumed idempotent lifting to lift the witness from $R/J$; it still needs the unit test that turns invertibility of the difference in $R/J$ into invertibility in $R$. The definition of cleanness relative to an ideal is also a prerequisite.

## Related results

- [Idempotent element for a multiplication](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotent-element.md)
- [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](../ideals-and-ideal-operations/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md)

## Sources

- Wolf Iberkleid and Warren Wm. McGovern, [*Classes of Commutative Clean Rings*](https://www.numdam.org/item/AFST_2010_6_19_S1_101_0.pdf), Annales de la Faculté des Sciences de Toulouse, série 6, 19, special issue (2010), §2, p. 105, regularity convention, and Theorem 2.4, conditions (1) and (7) and their proof, pp. 108–109.
