# Evaluation duality over an Artinian local ring

Let $(R,\mathfrak m,\kappa)$ be an [Artinian](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md) [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $E$ be an [injective hull](injective-hull.md) of $\kappa$.
For every [finite $R$-module](../../../modules/finitely-generated-module.md) $M$, the evaluation map

$$
M\longrightarrow\operatorname{Hom}_R(\operatorname{Hom}_R(M,E),E),
\qquad x\longmapsto(\varphi\longmapsto\varphi(x))
$$

is an isomorphism. In particular, $R=\operatorname{Hom}_R(E,E)$.

## Depends on

- [Artinian ring](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Injective hull of a module](injective-hull.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- [Injective hull of a module](injective-hull.md)

## Expansion

Proof inputs:
- Prove that $M$ and $\operatorname{Hom}_R(\operatorname{Hom}_R(M,E),E)$ have the same length for a finite $R$-module $M$ (Stacks Lemma 47.6.1, tag 08YX, cited in the proof of Lemma 47.6.2).
- Prove that an injective map between modules of the same finite length is an isomorphism.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.6 (Duality over Artinian local rings), Lemma 47.6.2, <https://stacks.math.columbia.edu/tag/08YY>.
