/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ArithmeticCurveClassification
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.TwoAffineCohomologyVanishing
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundlePullback

@[expose] public section

/-!
# Additivity of the degree of vector bundles on integral proper curves

On an integral proper curve over a field, the degree of the middle term of a short exact sequence
of vector bundles is the sum of the degrees of the outer terms.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal
open WantedExt.AlgebraicGeometry.HermitianModels (exists_affineCharts finiteDimensional_cohomology)

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsProperCurve f]

-- On an integral proper curve, `h⁰ - h¹` is additive in short exact sequences with
-- finite-dimensional cohomology whose first term is quasi-coherent.
private theorem finrankEuler01_shortExact_of_isProperCurve (S : ShortComplex X.Modules)
    (hS : S.ShortExact)
    (hM : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) S.X₁)
    (h₁ : ∀ i ≤ 1, FiniteDimensional k (cohomology f S.X₁ i))
    (h₂ : ∀ i ≤ 1, FiniteDimensional k (cohomology f S.X₂ i))
    (h₃ : FiniteDimensional k (cohomology f S.X₃ 0)) :
    finrankEuler01 f S.X₂ = finrankEuler01 f S.X₁ + finrankEuler01 f S.X₃ := by
  obtain ⟨U, V, t, -, hU, hV, hUV, ht, -⟩ :=
    exists_affineCharts f (IsProperCurve.topologicalKrullDim_eq_one f)
  exact finrankEuler01_shortExact_of_isQuasicoherent f S hS hM hU hV (ht ▸ hU.basicOpen t) hUV
    h₁ h₂ h₃

/-- The degree of vector bundles on an integral proper curve is additive in short exact
sequences. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.bundleDegree_shortExact
    (S : ShortComplex X.Modules) (hS : S.ShortExact) {a b c : ℕ}
    (hb : b = a + c) (h₁ : IsVectorBundle S.X₁ a) (h₂ : IsVectorBundle S.X₂ b)
    (h₃ : IsVectorBundle S.X₃ c) :
    bundleDegree f S.X₂ b h₂ = bundleDegree f S.X₁ a h₁ + bundleDegree f S.X₃ c h₃ := by
  subst hb
  rw [bundleDegree_eq_finrankEuler01_sub, bundleDegree_eq_finrankEuler01_sub,
    bundleDegree_eq_finrankEuler01_sub,
    finrankEuler01_shortExact_of_isProperCurve f S hS (vb_isQuasicoherent h₁)
      (fun _ hi ↦ finiteDimensional_cohomology f h₁ hi)
      (fun _ hi ↦ finiteDimensional_cohomology f h₂ hi)
      (finiteDimensional_cohomology f h₃ zero_le_one)]
  push_cast
  ring

omit [_root_.AlgebraicGeometry.IsIntegral X] in
-- On a proper curve over a field, isomorphic vector bundles of the same rank have the same
-- degree.
theorem bundleDegree_eq_of_iso {E F : X.Modules} {r : ℕ} (e : E ≅ F) (hE : IsVectorBundle E r)
    (hF : IsVectorBundle F r) : bundleDegree f E r hE = bundleDegree f F r hF := by
  rw [bundleDegree_eq_finrankEuler01_sub, bundleDegree_eq_finrankEuler01_sub,
    finrankEuler01_eq_of_iso f e]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
