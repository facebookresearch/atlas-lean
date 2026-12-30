# Artinian modules over a complete Noetherian local ring as submodules of powers of the injective hull of the residue field

Let $(R, \mathfrak m, \kappa)$ be a Noetherian [local ring](../../local-rings-and-residue-fields/local-ring.md) that is [complete](../../adic-and-derived-completion/adic-completion/adically-complete-module.md) for the $\mathfrak m$-adic topology, and let $E$ be an [injective hull](injective-hull.md) of $\kappa$.

1. The $R$-module $E$ is [Artinian](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-module.md).
2. For an $R$-module $M$ the following are equivalent:

    - $M$ is Artinian;
    - $M$ is isomorphic to a submodule of $E^a$ for some $a \ge 0$;
    - there is an exact sequence $0 \to M \to E^a \to E^b$ with $a, b \ge 0$.

This is the counterpart to the description of the finitely generated modules by exact sequences $R^b \to R^a \to M \to 0$.

## Depends on

- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Adically complete modules](../../adic-and-derived-completion/adic-completion/adically-complete-module.md)
- [Injective hull of a module](injective-hull.md)
- [Artinian module](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-module.md)

## Proof depends on

- [Maps to the injective hull of the residue field separate elements](maps-to-the-injective-hull-of-the-residue-field-separate-elements.md)
- [Endomorphisms of the injective hull of the residue field](matlis-endomorphism-ring.md), for $\operatorname{Hom}_R(E, E) = R$

## Expansion

A good expansion assigns to a submodule $N$ of $E$ the ideal of the elements of $R$ that annihilate $N$, and shows that different submodules in a chain have different ideals.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), <https://stacks.math.columbia.edu/tag/08Z1>, Lemma 47.7.7 (not read; unverified).

The form given here and its proof are derived here.
