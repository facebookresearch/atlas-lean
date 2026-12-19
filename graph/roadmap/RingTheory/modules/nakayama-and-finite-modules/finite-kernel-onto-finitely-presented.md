# Kernel of a map from a finite module onto a finitely presented module is finite

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $0 \to M_1 \to M_2 \to M_3 \to 0$ be a [short exact sequence](../../../Algebra/modules/exact-sequence-groups.md) of $R$-[modules](../../../Algebra/modules/module.md). If $M_3$ is [finitely presented](finite-presentation.md) and $M_2$ is [finitely generated](../finitely-generated-module.md), then $M_1$ is finitely generated.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Finite presentation of a module](finite-presentation.md)

## Proof depends on

- [Quotient of a finite module is finite](quotient-of-a-finite-module.md)

## Expansion

- Prove that for every short exact sequence $0 \to M_1 \to M_2 \to M_3 \to 0$ of $R$-modules with $M_1$ and $M_3$ finitely generated, $M_2$ is finitely generated (The Stacks Project, Lemma 10.5.3(1), Tag 0519).
- Prove that for natural numbers $m$ and $n$ and a presentation $R^{\oplus m} \to R^{\oplus n} \to M_3 \to 0$, there is a map $R^{\oplus n} \to M_2$ whose composite with $M_2 \to M_3$ equals the map $R^{\oplus n} \to M_3$ (The Stacks Project, Lemma 10.5.2, Tag 07JX).
- Prove the snake lemma: for a commutative diagram of $R$-modules with exact rows $M_1 \to M_2 \to M_3 \to 0$ and $0 \to N_1 \to N_2 \to N_3$ and vertical maps $\alpha$, $\beta$, $\gamma$, there is an exact sequence $\operatorname{Ker}\alpha \to \operatorname{Ker}\beta \to \operatorname{Ker}\gamma \to \operatorname{Coker}\alpha \to \operatorname{Coker}\beta \to \operatorname{Coker}\gamma$ (The Stacks Project, Lemma 10.4.1, Tag 07JW).

## Sources

- The Stacks Project, *Algebra*, [Tag 0519](https://stacks.math.columbia.edu/tag/0519), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.5.3 part (5) and its proof.
