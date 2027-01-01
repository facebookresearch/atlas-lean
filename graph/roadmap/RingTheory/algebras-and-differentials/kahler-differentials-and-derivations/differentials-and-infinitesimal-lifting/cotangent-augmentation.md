# The augmentation on zeroth cotangent homology

For a commutative ring map $R\to A$ and a simplicial polynomial resolution
$\varepsilon:P\to A$, how can the augmentation of its cotangent complex
$C(P)$ realize the comparison $H_0(L_{A/R})=H^0(L_{A/R})\cong\Omega_{A/R}$
with the universal derivation?

## Expansion

1. Does the degree-zero rule $a\otimes dx\mapsto a\,d(\varepsilon_0 x)$
   for $a\in A$ and $x\in P_0$ annihilate the difference of the two face
   maps from degree $-1$?
2. If $\tilde a\in P_0$ lifts $a$, is the class of $1\otimes d\tilde a$
   independent of the lift? Does the resulting assignment on $A$ define
   an $R$-derivation and induce an inverse on differentials?
3. How do both maps behave under a change of resolution and under
   commutative squares of ring maps?

## Depends on

- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Kähler differentials and the universal derivation](module-of-kahler-differentials.md)
- [Relative derivations](derivations-and-square-zero-lifts/relative-derivation.md)
- [The resolution cotangent complex](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-complex.md)

## Proof depends on

- [Naturality of the augmentation](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-augmentation-hom-naturality.md)
- [Simplicial operators on pure differentials](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-map-d.md)
- [Linear maps from an augmented cotangent module](../../../../Algebra/not-yet-classified/cotangent/cotangent-hom-equiv-derivation.md)
- [Cotangent maps for commutative squares](cotangent-functoriality.md)

## Sources

- ATLAS, `CommAlgCat.resolutionAugmentationHom_naturality` and `CommAlgCat.resolutionCotangentMap_D`, for the simplicial operators.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `KaehlerDifferential.linearMapEquivDerivation`, for the universal property of ordinary differentials.
