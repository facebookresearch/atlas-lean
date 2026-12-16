# Matlis duality

Let $(R, \mathfrak m, \kappa)$ be a complete Noetherian local ring and $E$ an
[injective hull](injective-hull.md) of $\kappa$. The functor $D = \operatorname{Hom}_R(-, E)$ is
an anti-equivalence between the category of $R$-modules satisfying the descending chain condition
and the category of $R$-modules satisfying the ascending chain condition (the finitely generated
modules), and $D \circ D$ is isomorphic to the identity on both.

In particular $D(R) = E$ and $D(E) = R$.

## Expansion

Proof inputs:
- Prove that $\operatorname{Hom}_R(-, E)$ is exact for an injective module $E$ (used in the proof of Stacks Proposition 47.7.8).

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Injective hull of a module](injective-hull.md)
- [Adically complete modules](../../adic-completion/adically-complete-module.md)
- [A module is Noetherian iff every increasing chain of submodules stabilizes](../../../noetherian-and-artinian-rings/noetherian-acc.md)
- [Artinian module](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-module.md)

## Proof depends on

- [Endomorphisms of the injective hull of the residue field](matlis-endomorphism-ring.md)
- [Characterizations of modules with chain conditions](modules-with-chain-conditions.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemma 47.7.7 and
  Proposition 47.7.8, <https://stacks.math.columbia.edu/tag/08Z1>.
