/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsRationalCoefficients
public import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeSmoothSingularSource
public import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeEvenDeRhamQuotientSource

/-!
# Wanted comparisons for singular integration and rational Chern classes

On a smooth real manifold modeled on `Coordinates n` with `ExteriorTheory`, the requests for
curvature-determinant forms and connection independence of their classes do not require
`SmoothSingularSource`. Integration over smooth singular simplices additionally assumes
`SmoothSingularSource`. The de Rham quasi-isomorphism and the rational Chern classes normalized by
integration also assume Hausdorffness and second countability. Under those two topological
hypotheses, the smooth-approximation quasi-isomorphism and injectivity of the rational-to-real
class map require `SmoothSingularSource` but not `ExteriorTheory`.
-/

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [SmoothSingularSource (n := n) (M := M)]

/-- Native parameter integration defines the fixed all-degree singular cochain map. -/
def_wanted native_smooth_singular_integration : SingularIntegrationSource (n := n) (M := M)


/-- This actual coefficient/smooth-restriction cohomology map is injective. -/
theorem_wanted native_rational_to_smooth_real_class_injective [T2Space M] [SecondCountableTopology M]
    (S : RationalCoefficientSource (n := n) (M := M)) (p : ℕ) :
  Function.Injective (rationalToSmoothRealClass S p).hom

/-- Construct the actual closed form with every prescribed curvature-determinant coefficient. -/
def_wanted native_connection_chernWeil_form {r : ℕ} (B : SmoothComplexBundle n M r)
    (C : SmoothConnection B) (q : ℕ) : ChernWeilFormSource B C q

/-- The actual integrated curvature coefficient has its uniquely normalized rational Chern class. -/
def_wanted native_rational_chern_class [T2Space M] [SecondCountableTopology M]
    {r : ℕ} (B : SmoothComplexBundle n M r) (C : SmoothConnection B)
    (I : SingularIntegrationSource (n := n) (M := M))
    (S : RationalCoefficientSource (n := n) (M := M))
    (q : ℕ) (P : ChernWeilFormSource B C q) (Q : EvenDeRhamQuotientSource (n := n) (M := M) q) :
  RationalChernClassSource B C I S q P Q
