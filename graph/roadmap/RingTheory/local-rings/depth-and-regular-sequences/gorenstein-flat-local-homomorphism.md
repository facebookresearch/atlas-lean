# Gorensteinness along a flat local homomorphism

Let $A \to B$ be a flat [local](../local-rings-and-residue-fields/local-ring-homomorphism.md) homomorphism of [Noetherian](../../noetherian-and-artinian-rings/noetherian-ring.md)
[local rings](../local-rings-and-residue-fields/local-ring.md), and let
$\mathfrak m_A$ be the [maximal ideal](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) of $A$. Then $B$ is a
[Gorenstein local ring](gorenstein-local-ring.md) if and only if both $A$ and
$B/\mathfrak m_A B$ are [Gorenstein local rings](gorenstein-local-ring.md).

## Depends on

- [Local maps between monoids](../local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Gorenstein local ring](gorenstein-local-ring.md)

## Proof depends on

- [A Gorenstein local ring is Cohen–Macaulay](gorenstein-cohen-macaulay.md)

## Expansion

- Define: a ring map $R\to S$ is flat if $S$ is flat as an $R$-module, that is, for every exact sequence $N_1\to N_2\to N_3$ of $R$-modules the sequence $S\otimes_R N_1\to S\otimes_R N_2\to S\otimes_R N_3$ is exact (The Stacks project authors, 2026, Tag 00HB).
- Prove that a Gorenstein Noetherian local ring $A$ has finite injective dimension as an $A$-module (used without proof in The Stacks project authors, 2026, Tag 0BJL).
- Prove that a flat local homomorphism of local rings is faithfully flat (The Stacks project authors, 2026, Tag 00HR).
- Prove that a Noetherian local ring $(A, \mathfrak m, \kappa)$ is Gorenstein if and only if $\operatorname{Ext}^i_A(\kappa, A) = 0$ for $i \gg 0$ (The Stacks project authors, 2026, Tag 0BJI).
- Prove that for a flat ring map $R \to R'$ with $R$ Noetherian, a finite $R$-module $M$ and an $R$-module $N$, $\operatorname{Ext}^i_R(M, N) \otimes_R R' = \operatorname{Ext}^i_{R'}(M \otimes_R R', N \otimes_R R')$ for all $i$ (The Stacks project authors, 2026, Tag 087R).
- Prove that for a ring map $A \to B$ the functor $R\operatorname{Hom}(B, -)$ is right adjoint to the restriction functor $D(B) \to D(A)$ (The Stacks project authors, 2026, Tag 0A70).
- Prove that for a finite local map $A \to B$ of Noetherian local rings and a normalized dualizing complex $\omega_A^\bullet$, $R\operatorname{Hom}(B, \omega_A^\bullet)$ is a normalized dualizing complex for $B$ (The Stacks project authors, 2026, Tag 0AX1).
- Prove that a Noetherian local ring $A$ with normalized dualizing complex $\omega_A^\bullet$ is Cohen–Macaulay if and only if $\omega_A^\bullet$ is concentrated in a single degree (The Stacks project authors, 2026, Tag 0AWS).
- Prove that a Gorenstein Noetherian local ring is Cohen–Macaulay (The Stacks project authors, 2026, Tag 0DW8).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemma 47.21.9,
  <https://stacks.math.columbia.edu/tag/0BJL>.
