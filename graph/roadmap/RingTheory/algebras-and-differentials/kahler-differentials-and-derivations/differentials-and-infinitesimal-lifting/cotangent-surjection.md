# Low cotangent homology of a surjection

For a surjection $P\to A$ of commutative rings with kernel $I$, what
information about $L_{A/P}$ can be extracted from the conormal module
$I/I^2$ without a regularity assumption?

## Expansion

1. How does the augmentation in degree zero interact with vanishing of
   $\Omega_{A/P}$? Which map compares $H^{-1}(L_{A/P})$ with $I/I^2$,
   with $A$ acting through $P/I$?
2. Can one identify the canonical lower truncation
   $\tau_{\ge -1}L_{A/P}$ with the complex $(I/I^2)[1]$ concentrated
   in degree $-1$? How would such a comparison respect maps of quotients?
3. Which additional hypotheses would be needed to say anything about
   vanishing below degree $-1$?

## Depends on

- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Canonical lower truncation](../../../../CategoryTheory/homological-algebra/complexes-and-homology/embeddings-truncations-and-shapes/canonical-upper-and-lower-cochain-truncations/lower-truncation.md)
- [The conormal module of an ideal](../../conormal-modules-and-cotangent-complexes/conormal-module-of-an-ideal/ideal-modulo-its-square.md)

## Proof depends on

- [The augmentation on zeroth cotangent homology](cotangent-augmentation.md)
- [Differentials of a surjective ring map](../k-hler-differentials/surjective-ring-maps-have-zero-differentials.md)
- [The presentation kernel and the first naive cotangent homology](presentation-kernel.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Ideal.Cotangent` and `KaehlerDifferential.subsingleton_of_surjective`, for the conormal module and vanishing of ordinary relative differentials.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `CochainComplex.truncGE`, for the truncation convention; `Algebra.H1Cotangent` concerns the naive complex.
