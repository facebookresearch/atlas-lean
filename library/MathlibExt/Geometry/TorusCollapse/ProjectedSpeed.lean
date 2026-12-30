/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.SectionalBound
public import MathlibExt.Geometry.TorusCollapse.DistanceSlope
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Speed of a projected curve

Express the extended length of a continuously differentiable curve on
the unit interval as a real speed integral. For a curve in a local
coordinate domain, the pullback form computes that same speed.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "I" => modelWithCornersSelf ℝ V
variable {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  {p : V → M} {G : SmoothMetric V}

local notation "d" => mfderiv I I
local notation "J" => modelWithCornersSelf ℝ ℝ

attribute [local instance 80] Bundle.instInnerProductSpaceReal
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal

variable [Bundle.RiemannianBundle (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

/-- The speed of a curve in a smooth Riemannian manifold at a given time. -/
@[expose] public noncomputable def speed (γ : ℝ → M) (t : ℝ) :=
  ‖mfderiv J I γ t (1 : ℝ)‖

variable {γ : ℝ → M}

/-- Speed is continuous for a continuously differentiable curve in a
smooth Riemannian manifold. -/
public theorem continuous_speed (hc : ContMDiff J I 1 γ) : Continuous (speed (V := V) γ) := by
  let v : (t : ℝ) → TangentSpace I (γ t) := fun t => mfderiv J I γ t (1 : ℝ)
  have hv : ContMDiff J (I).tangent 0 (fun t => (⟨γ t, v t⟩ : TangentBundle I M)) :=
    (hc.contMDiff_tangentMap (m := 0) (by simp)).comp
      ((contMDiff_vectorSpace_iff_contDiff (n := 0) (V := fun _ : ℝ => (1 : ℝ))).mpr
        contDiff_const)
  have h : Continuous (fun t => inner ℝ (v t) (v t)) :=
    continuous_iff_continuousAt.mpr fun t => by
      have hu := ContMDiffAt.inner_bundle (E := fun y : M => TangentSpace I y) (b := γ)
        (v := fun t => mfderiv J I γ t (1 : ℝ)) (w := fun t => mfderiv J I γ t (1 : ℝ))
        (hv t) (hv t)
      exact hu.continuousAt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using! h.sqrt

/-- On the unit interval the extended length of a continuously
differentiable curve in a smooth Riemannian manifold is the real
integral of speed converted to an extended nonnegative real. -/
public theorem path_length (hc : ContMDiff J I 1 γ) :
    Manifold.pathELength I γ 0 1 = ENNReal.ofReal (∫ t in (0 : ℝ)..1, speed (V := V) γ t) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((continuous_speed hc).integrableOn_Icc) (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  simp [speed]
  rfl

omit [IsManifold (modelWithCornersSelf ℝ V) ∞ M]
  [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ V) ∞ V
    (fun y : M => TangentSpace (modelWithCornersSelf ℝ V) y)]

/-- The speed of a projected curve at a point of differentiability
is computed by the pullback metric of a smooth local diffeomorphism. -/
public theorem projected_speed (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v)) {X : ℝ → V} {t : ℝ}
    (hx : DifferentiableAt ℝ X t) :
    Real.sqrt (G.sq (X t) (deriv X t)) = speed (V := V) (p ∘ X) t := by
  erw [SmoothMetric.sq, hg, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), speed,
    mfderiv_comp_apply _ ((hp.contMDiff _).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.mpr hx), mfderiv_eq_fderiv]
  rfl

private theorem speed_congr {η : ℝ → M} {t : ℝ} (he : Filter.EventuallyEq (nhds t) γ η) :
    speed (V := V) γ t = speed (V := V) η t := by
  have hh {a b : M} (e : a = b) (v : TangentSpace I a) :
      ‖tangentSpaceCast I a b v‖ = ‖v‖ := by subst b; rfl
  erw [speed, speed, he.mfderiv_eq, ContinuousLinearMap.comp_apply]
  exact hh he.eq_of_nhds.symm _

/-- At any time, a continuously differentiable curve in a smooth
Riemannian manifold admits a local lift through a chosen preimage under
a smooth local diffeomorphism with pullback metric. The lift is
differentiable at that time with the same speed. -/
public theorem local_lift (hp : IsLocalDiffeomorph I I ∞ p)
    (hg : ∀ x u v, G.g x u v = inner ℝ (d p x u) (d p x v)) (hc : ContMDiff J I 1 γ)
    (t : ℝ) {x : V} (he : γ t = p x) :
    ∃ X : ℝ → V, X t = x ∧ DifferentiableAt ℝ X t ∧
      Real.sqrt (G.sq (X t) (deriv X t)) = speed (V := V) γ t ∧
      Filter.EventuallyEq (nhds t) (p ∘ X) γ := by
  let e := hp x
  let X := e.localInverse ∘ γ
  have hx : DifferentiableAt ℝ X t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((e.contMDiffAt_localInverse.mdifferentiableAt (by simp)).comp_of_eq
        t ((hc t).mdifferentiableAt (by simp)) he)
  have h : Filter.EventuallyEq (nhds t) (p ∘ X) γ := by
    have ht : Filter.Tendsto γ (nhds t) (nhds (p x)) := he ▸ hc.continuous.continuousAt
    exact ht.eventually e.localInverse_eventuallyEq_right
  refine ⟨X, ?_, hx, (projected_speed hp hg hx).trans (speed_congr (V := V) h), h⟩
  rw [show X t = e.localInverse (γ t) from rfl, he]
  exact e.localInverse_eventuallyEq_left.eq_of_nhds

end MathlibExt.Geometry.TorusCollapse
