# Finite self-injective dimension characterizes finite-dimensional Gorenstein rings

Let $A$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md).
The following are equivalent:

1. $A$ has finite [injective dimension](../../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md) as an [$A$-module](../../../../Algebra/modules/module.md).
2. $A$ is a [Gorenstein ring](../../depth-and-regular-sequences/gorenstein-local-ring.md) and has finite [Krull dimension](../../krull-dimension/krull-dimension.md).

Under these equivalent conditions, $A[0]$ is a
[dualizing complex](dualizing-complex.md) for $A$.

## Expansion

- Define derived Hom over a ring.
- Prove that a Noetherian ring with a dualizing complex has finite dimension (Stacks, Tag 0A80).
- Prove that a Noetherian ring for which $A[0]$ is a dualizing complex is Gorenstein (Stacks, Tag 0DW9).
- Prove that an object $K$ of $D(R)$ has injective amplitude in $[a, b]$ if and only if $\operatorname{Ext}^i_R(R/I, K) = 0$ for all ideals $I \subset R$ and all $i \notin [a, b]$ (Stacks, Tag 0A5T).
- Prove that for a flat ring map $R \to R'$, a pseudo-coherent $K \in D(R)$ and $M \in D^+(R)$, the map $R\operatorname{Hom}_R(K, M) \otimes^{\mathbf L}_R R' \to R\operatorname{Hom}_{R'}(K \otimes^{\mathbf L}_R R', M \otimes^{\mathbf L}_R R')$ is an isomorphism (Stacks, Tag 0A6A).
- Prove that for a finite module $M$ over a Noetherian local ring $A$ with normalized dualizing complex $\omega_A^\bullet$, $\operatorname{Ext}^i_A(M, \omega_A^\bullet) \neq 0$ implies $-\dim(\operatorname{Supp}(M)) \le i \le 0$ (Stacks, Tag 0A7U).

## Depends on

- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Injective dimension of an object](../../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
- [Gorenstein local ring](../../depth-and-regular-sequences/gorenstein-local-ring.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)

## Proof depends on

- [Dualizing complex of a Noetherian ring](dualizing-complex.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemma 47.21.6, <https://stacks.math.columbia.edu/tag/0HB2>.
