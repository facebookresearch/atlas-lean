# Extension of finitely presented modules is finitely presented

Let $R$ be a commutative ring with identity and let $0 \to M_1 \to M_2 \to M_3 \to 0$ be a short exact sequence of $R$-modules, where $0$ denotes the zero module. If $M_1$ and $M_3$ are finitely presented, then $M_2$ is finitely presented. This includes the case where $M_1$ or $M_3$ is the zero module.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Finite presentation of a module](finite-presentation.md)

## Proof depends on

- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Finite presentation of a module](finite-presentation.md)
- [Extension of finite modules is finite](extension-of-finite-modules.md)
- [Quotient of a finitely presented module by a finite submodule is finitely presented](finitely-presented-quotient.md)
- [Kernel of a map from a finite module onto a finitely presented module is finite](finite-kernel-onto-finitely-presented.md)

## Expansion

- Prove that for natural numbers $n$ and $m$, a commutative diagram with exact rows $0 \to R^{\oplus n} \to R^{\oplus n+m} \to R^{\oplus m} \to 0$ and $0 \to M_1 \to M_2 \to M_3 \to 0$ and surjective vertical maps induces a short exact sequence $0 \to \ker(R^{\oplus n} \to M_1) \to \ker(R^{\oplus n+m} \to M_2) \to \ker(R^{\oplus m} \to M_3) \to 0$ (Lemma 10.5.3, proof of part 2).

## Sources

- The Stacks Project, *Algebra*, [Tag 0519](https://stacks.math.columbia.edu/tag/0519), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.5.3 part (2) and its proof.
