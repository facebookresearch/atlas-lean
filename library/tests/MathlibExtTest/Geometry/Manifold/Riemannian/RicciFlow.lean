/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import MathlibExt.Geometry.Manifold.Riemannian.RicciFlow
import MathlibExt.Geometry.Manifold.Riemannian.RoundSphere
import MathlibExt.Geometry.Manifold.Riemannian.VectorSpace

/-!
# Tests for `Manifold.IsRicciFlow` and `Manifold.IsNormalizedRicciFlow`

The constant family of Euclidean metrics on a finite-dimensional inner product space is a Ricci
flow on every interval. A constant family that is a Ricci flow on an interval with nonempty
interior is Ricci-flat, and a constant family that is a normalized Ricci flow on such an interval
is Einstein, `Ric = (R̄ / n) g`, so the time derivative condition is not vacuous and the normalizing
term enters with the factor `2 / n`. The normalized Ricci flow elaborates for families of metrics
on the unit `2`-sphere.
-/

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

namespace RicciFlowTests

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Euclidean metric of `F`, given by its inner product on every tangent space, as a `C^∞`
metric. -/
noncomputable def euclideanMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  { riemannianMetricVectorSpace F with
    contMDiff := (riemannianMetricVectorSpace F).contMDiff.of_le le_top }

/-- The constant family of Euclidean metrics is a Ricci flow on every interval. -/
example (J : Set ℝ) (hJ : J.OrdConnected) :
    IsRicciFlow 𝓘(ℝ, F) (fun _ ↦ euclideanMetric (F := F)) J := by
  refine ⟨hJ, (euclideanMetric.contMDiff.comp contMDiff_snd).contMDiffOn, fun t _ x v w ↦ ?_⟩
  have h : (letI : RiemannianBundle (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨(euclideanMetric (F := F)).toRiemannianMetric⟩
    ricci 𝓘(ℝ, F) x v w) = 0 := ricci_vectorSpace x v w
  convert hasDerivWithinAt_const (x := t) (s := J) (c := euclideanMetric.inner x v w) using 1
  exact mul_eq_zero_of_right _ h

end Euclidean

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A constant family that is a Ricci flow on an interval with nonempty interior is Ricci-flat. -/
example [BoundarylessManifold I M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {J : Set ℝ}
    (hJ : (interior J).Nonempty) (h : IsRicciFlow I (fun _ ↦ g₀) J) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
    ∀ (x : M) (v w : TangentSpace I x), ricci I x v w = 0 := by
  obtain ⟨t, ht⟩ := hJ
  have alg (a : ℝ) (ha : -2 * a = 0) : a = 0 := by linarith
  exact fun x v w ↦ alg _ <|
    (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)).eq_deriv _
      (h.2.2 t (interior_subset ht) x v w) (hasDerivWithinAt_const ..)

/-- A constant family that is a normalized Ricci flow on an interval with nonempty interior is
Einstein: its Ricci curvature is `R̄ / n` times the metric, where `R̄` is its average scalar
curvature. -/
example [T2Space M] [CompactSpace M] [BoundarylessManifold I M] (hn : 2 ≤ Module.finrank ℝ E)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {J : Set ℝ}
    (hJ : (interior J).Nonempty) (h : IsNormalizedRicciFlow I hn (fun _ ↦ g₀) J) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
    haveI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨⟨g₀.inner, g₀.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    ∀ (x : M) (v w : TangentSpace I x),
      ricci I x v w = (∫ y, scalarCurvature I y ∂riemannianVolume I M) /
        (riemannianVolume I M Set.univ).toReal / Module.finrank ℝ E * g₀.inner x v w := by
  obtain ⟨t, ht⟩ := hJ
  have hn₀ : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have alg (a r b : ℝ) (ha : -2 * a + 2 / (Module.finrank ℝ E : ℝ) * r * b = 0) :
      a = r / Module.finrank ℝ E * b := by
    field_simp at ha ⊢
    linarith
  exact fun x v w ↦ alg _ _ _ <|
    (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)).eq_deriv _
      (h.2.2 t (interior_subset ht) x v w) (hasDerivWithinAt_const ..)

end Constant

/-- The normalized Ricci flow elaborates for families of metrics on the unit `2`-sphere, such as
the constant family of round metrics. -/
example (J : Set ℝ) : Prop :=
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  IsNormalizedRicciFlow (𝓡 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (by simp)
    (fun _ ↦ roundSphereMetric) J

end RicciFlowTests
