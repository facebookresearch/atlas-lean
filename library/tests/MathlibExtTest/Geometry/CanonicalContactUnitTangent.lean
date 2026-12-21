/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.CanonicalContactUnitTangent

/-!
# Tests for the Sasaki metric and the Liouville form

The examples bound the Liouville form by the Sasaki metric, check orthogonality for vertical
velocities, and specialize the connection identity to a parallel test field.
-/

@[expose] public section

open Bundle
open MathlibExt.Geometry.CanonicalContactUnitTangentWanted
open MathlibExt.Geometry.MetricCompatibilityShared
open scoped Manifold ContDiff Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Type*} [TopologicalSpace D] {J : ModelWithCorners ℝ F D}
  [ChartedSpace D ↥(Manifold.unitTangentBundle I M)]
  [IsManifold J ∞ ↥(Manifold.unitTangentBundle I M)]
  [I.Boundaryless] [T2Space M] [J.Boundaryless]
  (hdim : 2 ≤ Module.finrank ℝ E)
  (hι : ContMDiff J I.tangent ∞ (smIncl (I := I) (M := M)))
  (hinj : ∀ p : ↥(Manifold.unitTangentBundle I M),
    Function.Injective (mfderiv J I.tangent (smIncl (I := I) (M := M)) p))
  (cov : CovariantDerivative I E (TangentSpace I (M := M)))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)

-- The projection formula and the unit norm give a bound by the Sasaki metric.
example (q : ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace J q) :
    let p := (canonicalContactStructure (hdim := hdim) (htor := htor) hι hinj cov hmet).val
    (p.2.2 q ξ) ^ 2 ≤ p.2.1.inner q ξ ξ := by
  let s := canonicalContactStructure hdim hι hinj cov htor hmet
  change (s.val.2.2 q ξ) ^ 2 ≤ s.val.2.1.inner q ξ ξ
  rw [s.property.2.2.2, s.property.2.2.1, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have h := abs_real_inner_le_norm (smVec q) (smDProj q ξ)
  have hv : ‖smVec q‖ = 1 := q.property
  rw [hv, one_mul] at h
  exact le_trans (by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2)
    (le_add_of_nonneg_right (sq_nonneg _))

-- A vertical velocity has no base contribution. Its connection component is orthogonal
-- to the unit vector, so adding that vector increases its squared length by exactly one.
example (q : ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace J q)
    (hvert : smDProj q ξ = 0) :
    let p := (canonicalContactStructure hdim hι hinj cov htor hmet).val
    ‖p.1 q ξ + smVec q‖ ^ 2 = p.2.1.inner q ξ ξ + 1 := by
  let s := canonicalContactStructure hdim hι hinj cov htor hmet
  change ‖s.val.1 q ξ + smVec q‖ ^ 2 = s.val.2.1.inner q ξ ξ + 1
  have hv : ‖smVec q‖ = 1 := q.property
  rw [norm_add_sq_real, s.property.1, hv, s.property.2.2.1, hvert, inner_zero_left,
    real_inner_self_eq_norm_sq, zero_add, mul_zero, add_zero, one_pow]

-- Along a curve, a test field parallel in the projected direction contributes no second term.
example (c : ℝ → ↥(Manifold.unitTangentBundle I M)) (ξ : TangentSpace J (c 0))
    (W : ∀ x : M, TangentSpace I x)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) J c 0 (ContinuousLinearMap.toSpanSingleton ℝ ξ))
    (hW : MDiffAt (T% W) (smProj (c 0))) (hpar : cov W (smProj (c 0)) (smDProj (c 0) ξ) = 0) :
    let K := (canonicalContactStructure hdim hι hinj cov htor hmet).val.1
    HasDerivAt (fun t ↦ inner ℝ (smVec (c t)) (W (smProj (c t))))
      (inner ℝ (K (c 0) ξ) (W (smProj (c 0)))) 0 := by
  have hp := (canonicalContactStructure hdim hι hinj cov htor hmet).property.2.1 c ξ W hc hW
  rw [hpar, inner_zero_right, add_zero] at hp
  exact hp
