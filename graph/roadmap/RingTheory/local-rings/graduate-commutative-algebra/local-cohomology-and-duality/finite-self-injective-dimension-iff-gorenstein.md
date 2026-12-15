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
- Prove the Ext criterion for injective amplitude (Stacks, Tag 0A5T) and that Ext groups commute with localization (Stacks, Tag 0A6A).
- Prove the degree bounds for $\operatorname{Ext}^i_A(M, \omega_A^\bullet)$ over a Noetherian local ring with normalized dualizing complex (Stacks, Tag 0A7U).

## Depends on

- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Injective dimension of an object](../../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
- [Gorenstein local ring](../../depth-and-regular-sequences/gorenstein-local-ring.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)

## Proof depends on

- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- Rings with a dualizing complex are universally catenary of finite dimension (Stacks, Tag 0A80).
- Gorenstein rings and invertible dualizing complexes (Stacks, Tag 0DW9).
- Injective amplitude via Ext (Stacks, Tag 0A5T).
- Base change for derived Hom (Stacks, Tag 0A6A).
- Degree bounds for Ext into a normalized dualizing complex (Stacks, Tag 0A7U).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemma 47.21.6, <https://stacks.math.columbia.edu/tag/0HB2>.
