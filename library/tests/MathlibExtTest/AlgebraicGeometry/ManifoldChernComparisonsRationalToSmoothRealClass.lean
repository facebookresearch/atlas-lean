/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeSmoothSingularSource
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsRationalCoefficients
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsRationalToSmoothRealClass

/-! # Tests for the injectivity of rational classes in real classes on smooth simplices -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open scoped Manifold ContDiff

namespace MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsRationalToSmoothRealClass

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

local instance instSmoothSingularSource : SmoothSingularSource (n := n) (M := M) :=
  native_smooth_singular_source

variable [T2Space M] [SecondCountableTopology M]

/-- A rational class is zero if the native coefficient inclusion sends its restriction to smooth
simplices to zero. -/
example (p : ℕ) (z : rationalCohomology (TopCat.of M) p)
    (hz : (rationalToSmoothRealClass
      (native_rational_singular_coefficient_source (n := n) (M := M)) p).hom z = 0) : z = 0 :=
  native_rational_to_smooth_real_class_injective _ p (hz.trans (map_zero _).symm)

/-- The model space itself, including the zero-dimensional case. -/
example (n p : ℕ) (S : RationalCoefficientSource (n := n) (M := Coordinates n)) :
    Function.Injective (rationalToSmoothRealClass S p).hom :=
  native_rational_to_smooth_real_class_injective S p

variable [ExteriorTheory ℝ (Coordinates n) M] {r : ℕ} (B : SmoothComplexBundle n M r)
  (C : SmoothConnection B) (I : SingularIntegrationSource (n := n) (M := M))
  (S : RationalCoefficientSource (n := n) (M := M))

/-- A rational Chern class is determined by its real normalization. -/
example (q : ℕ) (P : ChernWeilFormSource B C q) (Q : EvenDeRhamQuotientSource (n := n) (M := M) q)
    (c c' : RationalChernClassSource B C I S q P Q) : c.value = c'.value :=
  native_rational_to_smooth_real_class_injective S _ (c.normalized.trans c'.normalized.symm)

/-- If the real de Rham Chern classes of a bundle vanish in every positive degree, so do its
rational Chern classes. -/
example (P : ∀ q : ℕ, ChernWeilFormSource B C q)
    (Q : ∀ q : ℕ, EvenDeRhamQuotientSource (n := n) (M := M) q)
    (R : ∀ q : ℕ, RationalChernClassSource B C I S q (P q) (Q q))
    (hz : AllPositiveDeRhamChernZero B C P) : AllRationalChernZero B C I S P Q R :=
  allRationalChernZero_of_deRham B C I S P Q R
    (native_rational_to_smooth_real_class_injective S) hz

end MathlibExtTest.AlgebraicGeometry.ManifoldChernComparisonsRationalToSmoothRealClass
