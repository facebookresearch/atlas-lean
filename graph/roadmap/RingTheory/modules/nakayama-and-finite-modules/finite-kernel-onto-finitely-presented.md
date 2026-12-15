# Kernel of a map from a finite module onto a finitely presented module is finite

Let $R$ be a commutative ring with identity and let $0 \to M_1 \to M_2 \to M_3 \to 0$ be a short exact sequence of $R$-modules, where $0$ denotes the zero module. If $M_3$ is finitely presented and $M_2$ is finitely generated, then $M_1$ is finitely generated. This includes the case where $M_3$ is the zero module.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Finite presentation of a module](finite-presentation.md)

## Proof depends on

- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Finite presentation of a module](finite-presentation.md)
- [Extension of finite modules is finite](extension-of-finite-modules.md)
- [Quotient of a finite module is finite](quotient-of-a-finite-module.md)

## Expansion

- Prove that for natural numbers $m$ and $n$ and a presentation $R^{\oplus m} \to R^{\oplus n} \to M_3 \to 0$, there is a map $R^{\oplus n} \to M_2$ whose composite with $M_2 \to M_3$ equals the map $R^{\oplus n} \to M_3$ (Lemma 10.5.2).
- Prove that for natural numbers $m$ and $n$ and maps $R^{\oplus m} \to M_1$ and $R^{\oplus n} \to M_2$ making the diagram commute, there is an isomorphism $\operatorname{Coker}(R^{\oplus m} \to M_1) \cong \operatorname{Coker}(R^{\oplus n} \to M_2)$ (Lemma 10.5.3, proof of part 5).

## Sources

- The Stacks Project, *Algebra*, [Tag 0519](https://stacks.math.columbia.edu/tag/0519), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.5.3 part (5) and its proof.
