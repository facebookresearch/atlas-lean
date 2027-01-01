/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Semantics
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.FiniteType

/-!
# Smooth affine point tests determine the existential theory of a regular extension

## References

* P. Dittmann, "Two examples concerning existential undecidability in fields",
  The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87,
  arXiv:2211.01775v1, Section 4, Lemma 4.2.
-/

@[expose] public section

namespace WantedExt.Logic.SmoothAffinePointExistentialWanted

open AlgebraicGeometry CategoryTheory FirstOrder

universe u

/-- **Smooth affine point tests determine the existential theory of a regular extension.**
Let $F$ be a field and $E_1/F$, $E_2/F$ regular field extensions, i.e. separable with $F$
relatively algebraically closed in each $E_i$ (separable in the possibly transcendental sense:
every finitely generated intermediate field has a transcendence basis over $F$ over which it
is separable). Suppose that for every smooth geometrically integral affine variety $X$ over
$F$ (the spectrum of a finitely generated $F$-algebra, smooth and geometrically integral over
$F$), $X$ has an $E_1$-rational point if and only if it has an $E_2$-rational point (an
$F$-morphism from the spectrum of $E_i$). Then $E_1$ and $E_2$ satisfy the same existential
sentences (finite blocks of existential quantifiers followed by a quantifier-free formula) in
the ring language $\{+,-,\cdot,0,1\}$ expanded by a constant for each element of $F$.

Source: P. Dittmann, "Two examples concerning existential undecidability in fields",
The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87,
arXiv:2211.01775v1, Section 4, Lemma 4.2. -/
public theorem_wanted smooth_affine_point_existential_theory_eq
    (F E1 E2 : Type u) [Field F] [Field E1] [Field E2]
    [Algebra F E1] [Algebra F E2]
    (hsep1 : Algebra.IsTranscendentalSeparable F E1)
    (hrac1 : ∀ x : E1, IsAlgebraic F x → ∃ y : F, algebraMap F E1 y = x)
    (hsep2 : Algebra.IsTranscendentalSeparable F E2)
    (hrac2 : ∀ x : E2, IsAlgebraic F x → ∃ y : F, algebraMap F E2 y = x)
    (hpoints : ∀ (A : Type u) [CommRing A] [Algebra F A] [Algebra.FiniteType F A],
      Smooth (Spec.map (CommRingCat.ofHom (algebraMap F A)) :
        Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of F)) →
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap F A)) :
        Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of F)) →
      ((∃ g : Spec (CommRingCat.of E1) ⟶ Spec (CommRingCat.of A),
        g ≫ Spec.map (CommRingCat.ofHom (algebraMap F A)) =
          Spec.map (CommRingCat.ofHom (algebraMap F E1))) ↔
       (∃ g : Spec (CommRingCat.of E2) ⟶ Spec (CommRingCat.of A),
        g ≫ Spec.map (CommRingCat.ofHom (algebraMap F A)) =
          Spec.map (CommRingCat.ofHom (algebraMap F E2))))) :
    letI := Ring.compatibleRingOfRing E1
    letI := Language.constantsOn.structure (⇑(algebraMap F E1))
    letI := Ring.compatibleRingOfRing E2
    letI := Language.constantsOn.structure (⇑(algebraMap F E2))
    ∀ φ : (Language.ring.withConstants F).Sentence,
      φ.IsExistential →
      (φ ∈ (Language.ring.withConstants F).completeTheory E1 ↔
       φ ∈ (Language.ring.withConstants F).completeTheory E2)

end WantedExt.Logic.SmoothAffinePointExistentialWanted
