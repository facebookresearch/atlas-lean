# The conormal presentation of the first two degrees

Let $R\to A$ be a commutative ring map. Choose a polynomial presentation
$P=R[X_j\mid j\in J]\twoheadrightarrow A$ with kernel $I$. How does the
canonical lower truncation $\tau_{\ge -1}L_{A/R}$ compare with the complex

$$
[\ I/I^2\xrightarrow{\delta} A\otimes_P\Omega_{P/R}\ ],\qquad
\delta(x+I^2)=1\otimes dx
$$

in degrees $-1,0$?

## Expansion

1. How would transitivity for $R\to P\to A$ recover the conormal map,
   including its sign, on the class of each relation $x\in I$?
2. Can one identify $H^{-1}(L_{A/R})$ with the presentation kernel
   $\ker\delta$ and the augmentation with the quotient map on
   differentials? How would these identifications extend the ordinary
   conormal sequence to the left?
3. How do changes of generators act on the truncation and on the
   resulting sequence? What argument compares the complexes rather
   than just their individual homology modules?

## Depends on

- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Canonical lower truncation](../../../../CategoryTheory/homological-algebra/complexes-and-homology/embeddings-truncations-and-shapes/canonical-upper-and-lower-cochain-truncations/lower-truncation.md)
- [The conormal map](../k-hler-differentials/conormal-map-on-differentials.md)
- [The presentation kernel and the first naive cotangent homology](presentation-kernel.md)
- [Kähler differentials and the universal derivation](module-of-kahler-differentials.md)

## Proof depends on

- [The augmentation on zeroth cotangent homology](cotangent-augmentation.md)
- [Low cotangent homology of a surjection](cotangent-surjection.md)
- [The transitivity triangle of a tower](cotangent-transitivity.md)
- [The cotangent complex of a polynomial algebra](cotangent-polynomial-algebras.md)
- [Exactness in the conormal sequence](../k-hler-differentials/conormal-sequence-exact-at-the-middle.md)
- [Surjectivity on quotient differentials](../k-hler-differentials/quotient-differentials-surjectivity.md)
- [The long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Algebra.Extension.cotangentComplex_mk`, `Algebra.Extension.exact_cotangentComplex_toKaehler` and `Algebra.Generators.equivH1Cotangent`, for the differential, exactness and kernel comparison in the naive model only.
