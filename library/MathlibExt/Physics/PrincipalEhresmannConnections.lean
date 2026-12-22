/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Algebra.Torsor.Basic

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Principal Ehresmann connections

* `WantedExt.Physics.PrincipalEhresmann.principal_ehresmann_connections`
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.Physics.PrincipalEhresmann

open scoped Manifold ContDiff

/-- A finite-dimensional, Hausdorff, second countable smooth manifold without boundary. -/
structure SmoothManifold where
  Model : Type
  [modelNorm : NormedAddCommGroup Model]
  [modelSpace : NormedSpace ℝ Model]
  [finiteDimensional : FiniteDimensional ℝ Model]
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace Model Carrier]
  [smooth : IsManifold 𝓘(ℝ, Model) ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [secondCountable : SecondCountableTopology Carrier]

attribute [instance] SmoothManifold.modelNorm SmoothManifold.modelSpace
  SmoothManifold.finiteDimensional SmoothManifold.topology SmoothManifold.charts
  SmoothManifold.smooth SmoothManifold.hausdorff SmoothManifold.secondCountable

/-- Smooth principal bundles, with equivariant trivializations on an open cover. -/
structure PrincipalBundle where
  base : SmoothManifold
  total : SmoothManifold
  group : SmoothManifold
  [groupStructure : Group group.Carrier]
  [lieGroup : LieGroup 𝓘(ℝ, group.Model) ∞ group.Carrier]
  projection : ContMDiffMap 𝓘(ℝ, total.Model) 𝓘(ℝ, base.Model) total.Carrier base.Carrier ∞
  submersion : Manifold.IsSubmersion 𝓘(ℝ, total.Model) 𝓘(ℝ, base.Model) ∞ projection
  surjective : Function.Surjective projection
  rightAction : total.Carrier → group.Carrier → total.Carrier
  action_smooth : ContMDiff (𝓘(ℝ, total.Model).prod 𝓘(ℝ, group.Model))
    𝓘(ℝ, total.Model) ∞ (fun z : total.Carrier × group.Carrier => rightAction z.1 z.2)
  action_one : ∀ p, rightAction p 1 = p
  action_mul : ∀ p g h, rightAction (rightAction p g) h = rightAction p (g * h)
  preserves_fibers : ∀ p g, projection (rightAction p g) = projection p
  free : ∀ p g, rightAction p g = p → g = 1
  transitive : ∀ p q, projection p = projection q → ∃ g, rightAction p g = q
  locally_trivial : ∀ x : base.Carrier, ∃ U : Set base.Carrier,
    IsOpen U ∧ x ∈ U ∧ ∃ ψ : OpenPartialHomeomorph total.Carrier
      (base.Carrier × group.Carrier),
      ψ.source = projection ⁻¹' U ∧ ψ.target = U ×ˢ Set.univ ∧
      ContMDiffOn 𝓘(ℝ, total.Model) (𝓘(ℝ, base.Model).prod 𝓘(ℝ, group.Model))
        ∞ ψ ψ.source ∧
      ContMDiffOn (𝓘(ℝ, base.Model).prod 𝓘(ℝ, group.Model)) 𝓘(ℝ, total.Model)
        ∞ ψ.symm ψ.target ∧
      (∀ p ∈ ψ.source, (ψ p).1 = projection p) ∧
      ∀ p ∈ ψ.source, ∀ g, ψ (rightAction p g) = ((ψ p).1, (ψ p).2 * g)

attribute [instance] PrincipalBundle.groupStructure PrincipalBundle.lieGroup

/-- The Lie algebra is the tangent space of the structure group at the identity. -/
abbrev LieAlgebra (B : PrincipalBundle) := GroupLieAlgebra 𝓘(ℝ, B.group.Model) B.group.Carrier

/-- A model norm on the fixed tangent space at the identity. -/
@[instance_reducible] def lieNorm (B : PrincipalBundle) : NormedAddCommGroup (LieAlgebra B) :=
  inferInstanceAs (NormedAddCommGroup B.group.Model)

attribute [local instance] lieNorm

/-- The model norm is compatible with the Lie algebra's real vector space structure. -/
@[instance_reducible] def lieNormedSpace (B : PrincipalBundle) : NormedSpace ℝ (LieAlgebra B) :=
  inferInstanceAs (NormedSpace ℝ B.group.Model)

attribute [local instance] lieNorm lieNormedSpace

/-- Smooth Lie-algebra-valued one-forms on the total space. -/
abbrev OneForm (B : PrincipalBundle) :=
  Cₛ^∞⟮𝓘(ℝ, B.total.Model); B.total.Model →L[ℝ] LieAlgebra B,
    fun p : B.total.Carrier => TangentSpace 𝓘(ℝ, B.total.Model) p →L[ℝ] LieAlgebra B⟯

/-- The infinitesimal action is the differential of the orbit map at the identity. -/
def fundamental (B : PrincipalBundle) (p : B.total.Carrier) :
    LieAlgebra B →L[ℝ] TangentSpace 𝓘(ℝ, B.total.Model) p :=
  mfderiv 𝓘(ℝ, B.group.Model) 𝓘(ℝ, B.total.Model) (B.rightAction p) 1

/-- The adjoint map is the differential of conjugation at the identity. -/
def adjoint (B : PrincipalBundle) (g : B.group.Carrier) : LieAlgebra B →L[ℝ] LieAlgebra B :=
  mfderiv 𝓘(ℝ, B.group.Model) 𝓘(ℝ, B.group.Model) (fun h => g * h * g⁻¹) 1

/-- The vertical tangent space is the kernel of the projection differential. -/
abbrev vertical (B : PrincipalBundle) (p : B.total.Carrier) :=
  (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.base.Model) B.projection p).ker

/-- `form` is a principal connection form: it reproduces the generators of the infinitesimal action,
`form p (fundamental B p A) = A`, and is equivariant,
`form (p g) ((R_g)_* v) = Ad(g⁻¹) (form p v)`. -/
def IsConnection (B : PrincipalBundle) (form : OneForm B) : Prop :=
  (∀ p A, form p (fundamental B p A) = A) ∧
  ∀ p g v, form (B.rightAction p g)
    (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.total.Model) (fun q => B.rightAction q g) p v) =
      adjoint B g⁻¹ (form p v)

/-- Smooth sections of the endomorphism bundle of the total tangent bundle. -/
abbrev TangentEndomorphism (B : PrincipalBundle) :=
  Cₛ^∞⟮𝓘(ℝ, B.total.Model); B.total.Model →L[ℝ] B.total.Model,
    fun p : B.total.Carrier => TangentSpace 𝓘(ℝ, B.total.Model) p →L[ℝ]
      TangentSpace 𝓘(ℝ, B.total.Model) p⟯

/-- `H` is a principal connection given as a distribution: each `H p` is a complement of the
vertical space `vertical B p`, the right action carries `H p` onto `H (p g)`, and `H` is smooth,
expressed by a smooth projection with range `H p` and kernel `vertical B p`. -/
def IsHorizontal (B : PrincipalBundle)
    (H : ∀ p : B.total.Carrier, Submodule ℝ (TangentSpace 𝓘(ℝ, B.total.Model) p)) : Prop :=
  (∃ Q : TangentEndomorphism B, ∀ p,
    (Q p).range = H p ∧ (Q p).ker = vertical B p ∧ (Q p).comp (Q p) = Q p) ∧
  (∀ p, IsCompl (vertical B p) (H p)) ∧
  ∀ p g, (H p).map
    (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.total.Model) (fun q => B.rightAction q g) p).toLinearMap =
      H (B.rightAction p g)

/-- Tensorial one-forms: horizontal and adjoint equivariant. -/
def IsTensorial (B : PrincipalBundle) (form : OneForm B) : Prop :=
  (∀ p v, v ∈ vertical B p → form p v = 0) ∧
  ∀ p g v, form (B.rightAction p g)
    (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.total.Model) (fun q => B.rightAction q g) p v) =
      adjoint B g⁻¹ (form p v)

/-- Pullback of the base tangent bundle to the total space. -/
abbrev BaseTangent (B : PrincipalBundle) :=
  Bundle.Pullback (B.projection : B.total.Carrier → B.base.Carrier)
    (TangentSpace 𝓘(ℝ, B.base.Model) : B.base.Carrier → Type)

/-- The pullback tangent fibers retain their additive group structure. -/
instance baseTangentAddGroup (B : PrincipalBundle) (p : B.total.Carrier) :
    AddCommGroup (BaseTangent B p) :=
  inferInstanceAs (AddCommGroup (TangentSpace 𝓘(ℝ, B.base.Model) (B.projection p)))

/-- Smooth families of linear maps from base tangent vectors to the Lie algebra. -/
abbrev AdjointFormLift (B : PrincipalBundle) :=
  Cₛ^∞⟮𝓘(ℝ, B.total.Model); B.base.Model →L[ℝ] LieAlgebra B,
    fun p : B.total.Carrier => BaseTangent B p →L[ℝ] LieAlgebra B⟯

/-- Equivariant representatives of base one-forms with values in the associated adjoint bundle. -/
def IsAdjointForm (B : PrincipalBundle) (form : AdjointFormLift B) : Prop :=
  ∀ p g v, form (B.rightAction p g) v = adjoint B g⁻¹ (form p v)

/-- The fiber of `P ×_Ad 𝔤`: `(p, A)` is identified with `(p g, Ad(g⁻¹) A)`. -/
def AdjointFiber (B : PrincipalBundle) (x : B.base.Carrier) :=
  Quot (fun a b : {p : B.total.Carrier // B.projection p = x} × LieAlgebra B =>
    ∃ g : B.group.Carrier, b.1.val = B.rightAction a.1.val g ∧ b.2 = adjoint B g⁻¹ a.2)

/-- A smooth Lie-algebra-valued one-form on an open subset of the base. -/
abbrev LocalOneForm (B : PrincipalBundle) (U : TopologicalSpace.Opens B.base.Carrier) :=
  Cₛ^∞⟮𝓘(ℝ, B.base.Model); B.base.Model →L[ℝ] LieAlgebra B,
    fun x : U => TangentSpace 𝓘(ℝ, B.base.Model) x →L[ℝ] LieAlgebra B⟯

/-- The unit tangent vector to the real line at zero. -/
def unitTangent : TangentSpace 𝓘(ℝ) (0 : ℝ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1

section ODEParameter

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "𝕋" => Set.Icc (-2 : ℝ) 2

private lemma neg_two_le_two : (-2 : ℝ) ≤ 2 := by norm_num

private def curveExtend (γ : C(𝕋, E)) : ℝ → E := Set.IccExtend neg_two_le_two γ

omit [NormedSpace ℝ E] in
private lemma curveExtend_continuous (γ : C(𝕋, E)) : Continuous (curveExtend γ) :=
  γ.continuous.Icc_extend'

private def primitive (γ : C(𝕋, E)) (t : ℝ) : E := ∫ s in (0 : ℝ)..t, curveExtend γ s

private lemma primitive_hasDerivAt [CompleteSpace E] (γ : C(𝕋, E)) (t : ℝ) :
    HasDerivAt (primitive γ) (curveExtend γ t) t :=
  ((curveExtend_continuous γ).integral_hasStrictDerivAt 0 t).hasDerivAt

private lemma primitive_continuous [CompleteSpace E] (γ : C(𝕋, E)) :
    Continuous (primitive γ) :=
  continuous_iff_continuousAt.2 fun t => (primitive_hasDerivAt γ t).continuousAt

private def integralOperator [CompleteSpace E] : C(𝕋, E) →L[ℝ] C(𝕋, E) :=
  LinearMap.mkContinuous
    { toFun := fun γ =>
        ⟨fun t => primitive γ t, (primitive_continuous γ).comp continuous_subtype_val⟩
      map_add' := fun γ δ => by
        ext t
        exact intervalIntegral.integral_add ((curveExtend_continuous γ).intervalIntegrable _ _)
          ((curveExtend_continuous δ).intervalIntegrable _ _)
      map_smul' := fun c γ => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    2 (fun γ => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t.val)
        (f := curveExtend γ) (C := ‖γ‖) (fun s _ => γ.norm_coe_le_norm _)
      have ht : |t.val - 0| ≤ 2 := by
        rw [sub_zero, abs_le]
        exact ⟨t.2.1, t.2.2⟩
      calc ‖primitive γ t.val‖ ≤ ‖γ‖ * |t.val - 0| := h
        _ ≤ ‖γ‖ * 2 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = 2 * ‖γ‖ := mul_comm _ _)

private lemma integralOperator_apply [CompleteSpace E] (γ : C(𝕋, E)) (t : 𝕋) :
    integralOperator γ t = primitive γ t := rfl

private def nemytskii (g : E → F) (hg : Continuous g) : C(𝕋, E) → C(𝕋, F) :=
  fun γ => (⟨g, hg⟩ : C(E, F)).comp γ

private def pointwiseApply : C(𝕋, E →L[ℝ] F) →L[ℝ] C(𝕋, E) →L[ℝ] C(𝕋, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (Φ : C(𝕋, E →L[ℝ] F)) (γ : C(𝕋, E)) =>
        (⟨fun t => Φ t (γ t), Φ.continuous.clm_apply γ.continuous⟩ : C(𝕋, F)))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp))
    1 (fun Φ γ => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
      exact ((Φ t).le_opNorm _).trans (mul_le_mul (Φ.norm_coe_le_norm t)
        (γ.norm_coe_le_norm t) (norm_nonneg (γ t)) (norm_nonneg Φ)))

private lemma nemytskii_hasFDerivAt [ProperSpace E] (g : E → F) (hg : ContDiff ℝ 1 g)
    (γ : C(𝕋, E)) :
    HasFDerivAt (nemytskii g hg.continuous)
      (pointwiseApply (nemytskii (fderiv ℝ g) (hg.continuous_fderiv one_ne_zero) γ)) γ := by
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hK : IsCompact (Metric.cthickening 1 (range γ)) :=
    (isCompact_range γ.continuous).cthickening
  have hU := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hD.continuousOn)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hUδ⟩ := hU c hc
  have hball : ∀ᶠ h in 𝓝 (0 : C(𝕋, E)), ‖h‖ < min δ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : C(𝕋, E)) (lt_min hδ one_pos)] with h hh
    simpa using hh
  filter_upwards [hball] with h hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  have hev : (nemytskii g hg.continuous (γ + h) - nemytskii g hg.continuous γ -
      pointwiseApply (nemytskii (fderiv ℝ g) hD γ) h) t =
        g (γ t + h t) - g (γ t) - fderiv ℝ g (γ t) (h t) := by
    simp only [ContinuousMap.sub_apply]
    rfl
  rw [hev]
  have hht : ‖h t‖ ≤ ‖h‖ := h.norm_coe_le_norm t
  have hmem : ∀ z ∈ Metric.closedBall (γ t) ‖h t‖, ‖fderiv ℝ g z - fderiv ℝ g (γ t)‖ ≤ c := by
    intro z hz
    have hz' : dist z (γ t) < min δ 1 := (Metric.mem_closedBall.mp hz).trans_lt (hht.trans_lt hh)
    have hzK : z ∈ Metric.cthickening 1 (range γ) :=
      Metric.mem_cthickening_of_dist_le z (γ t) 1 _ (mem_range_self t)
        (hz'.le.trans (min_le_right _ _))
    have htK : γ t ∈ Metric.cthickening 1 (range γ) :=
      Metric.self_subset_cthickening _ (mem_range_self t)
    rw [← dist_eq_norm]
    exact (hUδ z hzK (γ t) htK (hz'.trans_le (min_le_left _ _))).le
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := g) (f' := fderiv ℝ g) (φ := fderiv ℝ g (γ t)) (s := Metric.closedBall (γ t) ‖h t‖)
    (x := γ t) (y := γ t + h t)
    (fun z _ => (hdiff z).hasFDerivAt.hasFDerivWithinAt) hmem (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_self_add_left])
  rw [add_sub_cancel_left] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left hht hc.le)

private lemma nemytskii_contDiff_nat [ProperSpace E] (n : ℕ) :
    ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (g : E → F')
      (hg : ContDiff ℝ ∞ g), ContDiff ℝ n (nemytskii g hg.continuous) := by
  induction n with
  | zero =>
    intro F' _ _ g hg
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun γ =>
      (nemytskii_hasFDerivAt g (hg.of_le (by simp)) γ).continuousAt)
  | succ n ih =>
    intro F' _ _ g hg
    have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hP : ContDiff ℝ n (fun Ψ : C(𝕋, E →L[ℝ] F') => pointwiseApply (F := F') Ψ) :=
      ContinuousLinearMap.contDiff _
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun γ => pointwiseApply (nemytskii (fderiv ℝ g) hD.continuous γ),
      hP.comp (ih _ hD),
      fun γ => nemytskii_hasFDerivAt g (hg.of_le (by simp)) γ⟩

private lemma nemytskii_contDiff [ProperSpace E] (g : E → F) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (nemytskii g hg.continuous) :=
  contDiff_infty.2 fun n => nemytskii_contDiff_nat n g hg

private def pairOperator : P × C(𝕋, E) →L[ℝ] C(𝕋, E × P) :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun t => (z.2 t, z.1), by fun_prop⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
    1 (fun z => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
      exact norm_prod_le_iff.2 ⟨(z.2.norm_coe_le_norm t).trans (norm_snd_le z), norm_fst_le z⟩)

/-- Smooth dependence on a parameter for the flow of a smooth time-independent vector field which
vanishes at the zero parameter, on the time interval `[-2, 2]`. -/
private lemma ode_parameter_smooth [ProperSpace E] [ProperSpace P]
    (f : E × P → E) (hf : ContDiff ℝ ∞ f) (hzero : ∀ x, f (x, 0) = 0) :
    ∃ y : P → ℝ → E,
      (∀ ε > 0, ∀ᶠ a in 𝓝 (0 : P), ∀ t ∈ Icc (-2 : ℝ) 2, ‖y a t‖ < ε) ∧
      (∀ᶠ a in 𝓝 (0 : P), y a 0 = 0 ∧
        ∀ t ∈ Icc (-2 : ℝ) 2, HasDerivAt (y a) (f (y a t, a)) t) ∧
      ∀ m : ℕ, ∀ᶠ a in 𝓝 (0 : P), ContDiffAt ℝ m (fun b => y b 1) a := by
  let Φ : P × C(𝕋, E) → C(𝕋, E) := fun z =>
    z.2 - integralOperator (nemytskii f hf.continuous (pairOperator z))
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_snd.sub (integralOperator.contDiff.comp
      ((nemytskii_contDiff f hf).comp pairOperator.contDiff))
  have hDf0 : ∀ v : E, fderiv ℝ f (0, 0) (v, 0) = 0 := by
    intro v
    have h1 : HasFDerivAt (f ∘ fun x : E => (x, (0 : P)))
        (fderiv ℝ f (0, 0) ∘L ContinuousLinearMap.inl ℝ E P) 0 :=
      HasFDerivAt.comp (g := f) (f := fun x : E => (x, (0 : P))) (0 : E)
        ((hf.differentiable (by simp)) (0, 0)).hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : E) (0 : P))
    have h2 : HasFDerivAt (f ∘ fun x : E => (x, (0 : P))) (0 : E →L[ℝ] E) 0 := by
      have he : (f ∘ fun x : E => (x, (0 : P))) = fun _ => 0 := funext fun x => hzero x
      rw [he]
      exact hasFDerivAt_const 0 0
    have h3 := congrArg (fun L : E →L[ℝ] E => L v) (h1.unique h2)
    simpa using h3
  have hderiv : HasFDerivAt Φ (ContinuousLinearMap.snd ℝ P C(𝕋, E) - integralOperator ∘L
      ((pointwiseApply (nemytskii (fderiv ℝ f) (hf.continuous_fderiv (by simp))
        (pairOperator (0, 0)))) ∘L pairOperator)) (0, 0) :=
    hasFDerivAt_snd.sub (integralOperator.hasFDerivAt.comp _
      ((nemytskii_hasFDerivAt f (hf.of_le (by simp)) _).comp _ pairOperator.hasFDerivAt))
  have hinr : fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inr ℝ P C(𝕋, E) =
      ContinuousLinearMap.id ℝ C(𝕋, E) := by
    rw [hderiv.fderiv]
    refine ContinuousLinearMap.ext fun γ => ?_
    have hz : pointwiseApply (nemytskii (fderiv ℝ f) (hf.continuous_fderiv (by simp))
        (pairOperator ((0 : P), (0 : C(𝕋, E))))) (pairOperator ((0 : P), γ)) = 0 := by
      ext t
      exact hDf0 (γ t)
    change γ - integralOperator (pointwiseApply _ (pairOperator ((0 : P), γ))) = γ
    rw [hz, map_zero, sub_zero]
  have hinv : (fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inr ℝ P C(𝕋, E)).IsInvertible := by
    rw [hinr]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hcd : ContDiffAt ℝ ∞ Φ (0, 0) := hΦ.contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let ψ := hcd.implicitFunction hn hinv
  have hψ0 : ψ 0 = 0 := hcd.implicitFunction_apply_self hn hinv
  have hψeq : ∀ᶠ a in 𝓝 (0 : P), Φ (a, ψ a) = Φ (0, 0) :=
    hcd.eventually_apply_implicitFunction hn hinv
  have hψcd : ContDiffAt ℝ ∞ ψ 0 := hcd.contDiffAt_implicitFunction hn hinv
  have hN0 : nemytskii f hf.continuous (pairOperator ((0 : P), (0 : C(𝕋, E)))) = 0 := by
    ext t
    exact hzero 0
  have hΦ0 : Φ (0, 0) = 0 := by
    change (0 : C(𝕋, E)) - integralOperator (nemytskii f hf.continuous (pairOperator (0, 0))) = 0
    rw [hN0, map_zero, sub_zero]
  let y : P → ℝ → E := fun a => primitive (nemytskii f hf.continuous (pairOperator (a, ψ a)))
  have hfix : ∀ᶠ a in 𝓝 (0 : P), ∀ t (ht : t ∈ Icc (-2 : ℝ) 2), ψ a ⟨t, ht⟩ = y a t := by
    filter_upwards [hψeq] with a ha t ht
    rw [hΦ0] at ha
    exact congrArg (fun γ : C(𝕋, E) => γ ⟨t, ht⟩) (sub_eq_zero.mp ha)
  refine ⟨y, fun ε hε => ?_, ?_, fun m => ?_⟩
  · have hball : ∀ᶠ a in 𝓝 (0 : P), ψ a ∈ Metric.ball (0 : C(𝕋, E)) ε := by
      have h := hψcd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (ψ 0) hε)
      rw [hψ0] at h
      exact h
    filter_upwards [hball, hfix] with a ha hfa t ht
    rw [← hfa t ht]
    rw [mem_ball_zero_iff] at ha
    exact (ContinuousMap.norm_coe_le_norm _ _).trans_lt ha
  · filter_upwards [hfix] with a hfa
    refine ⟨intervalIntegral.integral_same, fun t ht => ?_⟩
    have hd := primitive_hasDerivAt (nemytskii f hf.continuous (pairOperator (a, ψ a))) t
    rw [curveExtend, Set.IccExtend_of_mem _ _ ht] at hd
    change HasDerivAt (y a) (f (ψ a ⟨t, ht⟩, a)) t at hd
    rw [hfa t ht] at hd
    exact hd
  · have hm : ContDiffAt ℝ m ψ 0 := contDiffAt_infty.1 hψcd m
    filter_upwards [hm.eventually (by simp), hfix.eventually_nhds] with a ha hfa
    let L : C(𝕋, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (⟨1, by norm_num, by norm_num⟩ : 𝕋)
    have heq : (fun b => y b 1) =ᶠ[𝓝 a] L ∘ ψ := by
      filter_upwards [hfa] with b hb
      exact (hb 1 ⟨by norm_num, by norm_num⟩).symm
    exact (L.contDiff.contDiffAt.comp a ha).congr_of_eventuallyEq heq

end ODEParameter

section Helpers

variable (B : PrincipalBundle)

local notation "Iₚ" => 𝓘(ℝ, B.total.Model)
local notation "Iₘ" => 𝓘(ℝ, B.base.Model)
local notation "I₉" => 𝓘(ℝ, B.group.Model)

private lemma smoothOrbit (p : B.total.Carrier) :
    ContMDiff I₉ Iₚ ∞ (B.rightAction p) :=
  B.action_smooth.comp (contMDiff_const.prodMk contMDiff_id)

private lemma smoothRightTranslation (g : B.group.Carrier) :
    ContMDiff Iₚ Iₚ ∞ (fun p => B.rightAction p g) :=
  B.action_smooth.comp (contMDiff_id.prodMk contMDiff_const)

private lemma fundamental_mem_vertical (p : B.total.Carrier) (A : LieAlgebra B) :
    fundamental B p A ∈ vertical B p := by
  change mfderiv Iₚ Iₘ B.projection p (fundamental B p A) = 0
  have h := mfderiv_comp_apply (I := I₉) (I' := Iₚ) (I'' := Iₘ)
    (f := B.rightAction p) (g := B.projection) (1 : B.group.Carrier)
    (B.projection.contMDiff.mdifferentiableAt (by simp))
    ((smoothOrbit B p).mdifferentiableAt (by simp)) A
  have he : (B.projection : B.total.Carrier → B.base.Carrier) ∘ B.rightAction p =
      fun _ => B.projection p :=
    funext (B.preserves_fibers p)
  rw [he, mfderiv_const, zero_apply, B.action_one] at h
  exact h.symm

private lemma fundamental_smooth (A : LieAlgebra B) :
    ContMDiff Iₚ (Iₚ).tangent ∞
      (fun p : B.total.Carrier => (⟨p, fundamental B p A⟩ :
        TangentBundle Iₚ B.total.Carrier)) := by
  let f : B.total.Carrier → TangentBundle ((Iₚ).prod I₉)
      (B.total.Carrier × B.group.Carrier) := fun p =>
    (equivTangentBundleProd Iₚ B.total.Carrier I₉ B.group.Carrier).symm
      ((⟨p, 0⟩ : TangentBundle Iₚ B.total.Carrier),
        (⟨1, A⟩ : TangentBundle I₉ B.group.Carrier))
  have hf : ContMDiff Iₚ ((Iₚ).prod I₉).tangent ∞ f :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace Iₚ : B.total.Carrier → Type)).prodMk
        contMDiff_const)
  have h := (B.action_smooth.contMDiff_tangentMap (by simp)).comp hf
  have he : tangentMap ((Iₚ).prod I₉) Iₚ
      (fun z : B.total.Carrier × B.group.Carrier => B.rightAction z.1 z.2) ∘ f =
      fun p => (⟨p, fundamental B p A⟩ : TangentBundle Iₚ B.total.Carrier) := by
    funext p
    change (⟨B.rightAction p 1, mfderiv ((Iₚ).prod I₉) Iₚ
      (fun z : B.total.Carrier × B.group.Carrier => B.rightAction z.1 z.2)
      (p, 1) (0, A)⟩ : TangentBundle Iₚ B.total.Carrier) = ⟨p, fundamental B p A⟩
    rw [mfderiv_prod_eq_add_apply (B.action_smooth.mdifferentiableAt (by simp))]
    simp only [map_zero, zero_add]
    exact Bundle.TotalSpace.ext (B.action_one p) HEq.rfl
  rwa [he] at h

private lemma smoothConjugation (g : B.group.Carrier) :
    ContMDiff I₉ I₉ ∞ (fun h => g * h * g⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

private lemma adjoint_one (A : LieAlgebra B) : adjoint B 1 A = A := by
  unfold adjoint
  have he : (fun h : B.group.Carrier => 1 * h * (1 : B.group.Carrier)⁻¹) = id := by
    funext h
    simp
  rw [he, mfderiv_id]
  rfl

private lemma adjoint_mul (g h : B.group.Carrier) (A : LieAlgebra B) :
    adjoint B (g * h) A = adjoint B g (adjoint B h A) := by
  have he : (fun k => (g * h) * k * (g * h)⁻¹) =
      (fun k => g * k * g⁻¹) ∘ (fun k => h * k * h⁻¹) := by
    funext k
    simp [mul_assoc]
  have hc := mfderiv_comp_apply_of_eq (I := I₉) (I' := I₉) (I'' := I₉)
    (x := (1 : B.group.Carrier)) (y := 1) ((smoothConjugation B g).mdifferentiableAt (by simp))
    ((smoothConjugation B h).mdifferentiableAt (by simp)) (by simp) A
  rw [← he] at hc
  exact hc

private def adjointEquiv (g : B.group.Carrier) : LieAlgebra B ≃L[ℝ] LieAlgebra B where
  toLinearEquiv :=
    { (adjoint B g).toLinearMap with
      invFun := adjoint B g⁻¹
      left_inv := fun A => by
        change adjoint B g⁻¹ (adjoint B g A) = A
        rw [← adjoint_mul, inv_mul_cancel, adjoint_one]
      right_inv := fun A => by
        change adjoint B g (adjoint B g⁻¹ A) = A
        rw [← adjoint_mul, mul_inv_cancel, adjoint_one] }
  continuous_toFun := (adjoint B g).continuous
  continuous_invFun := (adjoint B g⁻¹).continuous

open scoped Topology

private lemma projection_and_vertical (p : B.total.Carrier) :
    Function.Surjective (mfderiv Iₚ Iₘ B.projection p) ∧
      Function.Injective (fundamental B p) ∧
      ∀ v ∈ vertical B p, ∃ A, fundamental B p A = v := by
  obtain ⟨U, hU, hpU, ψ, hsource, _, hψ, hψinv, hfst, hact⟩ :=
    B.locally_trivial (B.projection p)
  have hp : p ∈ ψ.source := by rwa [hsource]
  have ht := ψ.map_source hp
  have hd := (hψ.contMDiffAt (ψ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hi := (hψinv.contMDiffAt (ψ.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  let D := mfderiv Iₚ ((Iₘ).prod I₉) ψ p
  let E := mfderiv ((Iₘ).prod I₉) Iₚ ψ.symm (ψ p)
  have hED (v : B.total.Model) : E (D v) = v := by
    have he : (ψ.symm : B.base.Carrier × B.group.Carrier → B.total.Carrier) ∘ ψ
        =ᶠ[𝓝 p] id :=
      Filter.Eventually.mono (ψ.open_source.mem_nhds hp) fun q hq => ψ.left_inv hq
    have hc := mfderiv_comp_apply (I := Iₚ) (I' := (Iₘ).prod I₉) (I'' := Iₚ) p hi hd v
    rw [he.mfderiv_eq, mfderiv_id] at hc
    exact hc.symm
  have hDE (v : B.base.Model × B.group.Model) : D (E v) = v := by
    have he : (ψ : B.total.Carrier → B.base.Carrier × B.group.Carrier) ∘ ψ.symm
        =ᶠ[𝓝 (ψ p)] id :=
      Filter.Eventually.mono (ψ.open_target.mem_nhds ht) fun q hq => ψ.right_inv hq
    have hc := mfderiv_comp_apply_of_eq (I := (Iₘ).prod I₉) (I' := Iₚ)
      (I'' := (Iₘ).prod I₉) (ψ p) hd hi (ψ.left_inv hp) v
    rw [he.mfderiv_eq, mfderiv_id] at hc
    exact hc.symm
  have hπ (v : B.total.Model) : mfderiv Iₚ Iₘ B.projection p v = (D v).1 := by
    have he : Prod.fst ∘ (ψ : B.total.Carrier → B.base.Carrier × B.group.Carrier)
        =ᶠ[𝓝 p] B.projection :=
      Filter.Eventually.mono (ψ.open_source.mem_nhds hp) hfst
    have hc := mfderiv_comp_apply (I := Iₚ) (I' := (Iₘ).prod I₉) (I'' := Iₘ) p
      mdifferentiableAt_fst hd v
    rw [he.mfderiv_eq, mfderiv_fst] at hc
    exact hc
  let L := mfderiv I₉ I₉ (fun g => (ψ p).2 * g) 1
  let K := mfderiv I₉ I₉ (fun g => (ψ p).2⁻¹ * g) (ψ p).2
  have hKL (A : B.group.Model) : K (L A) = A := by
    have hc := mfderiv_comp_apply_of_eq (I := I₉) (I' := I₉) (I'' := I₉)
      (x := (1 : B.group.Carrier))
      (mdifferentiableAt_mul_left (a := (ψ p).2⁻¹))
      (mdifferentiableAt_mul_left (a := (ψ p).2)) (mul_one _) A
    have he : (fun g => (ψ p).2⁻¹ * g) ∘ (fun g => (ψ p).2 * g) = id := by
      funext g
      simp
    rw [he, mfderiv_id] at hc
    exact hc.symm
  have hLK (A : B.group.Model) : L (K A) = A := by
    have hc := mfderiv_comp_apply_of_eq (I := I₉) (I' := I₉) (I'' := I₉)
      (x := (ψ p).2)
      (mdifferentiableAt_mul_left (a := (ψ p).2))
      (mdifferentiableAt_mul_left (a := (ψ p).2⁻¹)) (inv_mul_cancel _) A
    have he : (fun g => (ψ p).2 * g) ∘ (fun g => (ψ p).2⁻¹ * g) = id := by
      funext g
      simp
    rw [he, mfderiv_id] at hc
    exact hc.symm
  have hF (A : LieAlgebra B) : D (fundamental B p A) = (0, L A) := by
    have he : (ψ : B.total.Carrier → B.base.Carrier × B.group.Carrier) ∘ B.rightAction p =
        fun g => ((ψ p).1, (ψ p).2 * g) := funext (hact p hp)
    have hc := mfderiv_comp_apply_of_eq (I := I₉) (I' := Iₚ) (I'' := (Iₘ).prod I₉)
      (x := (1 : B.group.Carrier)) hd ((smoothOrbit B p).mdifferentiableAt (by simp))
      (B.action_one p) A
    rw [he, mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_mul_left,
      mfderiv_const] at hc
    exact hc.symm
  refine ⟨fun v => ⟨E (v, 0), by rw [hπ, hDE]⟩, ?_, ?_⟩
  · intro A A' h
    have h' := congrArg D h
    rw [hF, hF] at h'
    have h'' := congrArg (fun z : B.base.Model × B.group.Model => K z.2) h'
    simpa only [hKL] using h''
  · intro v hv
    have hv' : (D v).1 = 0 := (hπ v).symm.trans hv
    refine ⟨K (D v).2, ?_⟩
    calc
      fundamental B p (K (D v).2) = E (D (fundamental B p (K (D v).2))) := (hED _).symm
      _ = v := by rw [hF, hLK, ← hv', Prod.eta, hED]

private lemma vertical_equiv (p : B.total.Carrier) :
    ∃ e : LieAlgebra B ≃L[ℝ] vertical B p, ∀ A, (e A).val = fundamental B p A := by
  let F := (fundamental B p).codRestrict (vertical B p) (fundamental_mem_vertical B p)
  obtain ⟨_, hi, hs⟩ := projection_and_vertical B p
  have hF : Function.Bijective F :=
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun v =>
      (hs v.val v.property).imp fun _ h => Subtype.ext h⟩
  let : FiniteDimensional ℝ (LieAlgebra B) := B.group.finiteDimensional
  let : FiniteDimensional ℝ (TangentSpace Iₚ p) := B.total.finiteDimensional
  refine ⟨(LinearEquiv.ofBijective F.toLinearMap hF).toContinuousLinearEquiv, fun _ => rfl⟩

private abbrev rightDerivative (p : B.total.Carrier) (g : B.group.Carrier) :=
  mfderiv Iₚ Iₚ (fun q => B.rightAction q g) p

private lemma projection_rightDerivative (p : B.total.Carrier) (g : B.group.Carrier)
    (v : TangentSpace Iₚ p) :
    mfderiv Iₚ Iₘ B.projection (B.rightAction p g) (rightDerivative B p g v) =
      mfderiv Iₚ Iₘ B.projection p v := by
  have he : (B.projection : B.total.Carrier → B.base.Carrier) ∘
      (fun q => B.rightAction q g) = B.projection :=
    funext fun q => B.preserves_fibers q g
  have hc := mfderiv_comp_apply p (B.projection.contMDiff.mdifferentiableAt (by simp))
    ((smoothRightTranslation B g).mdifferentiableAt (by simp)) v
  rw [he] at hc
  exact hc.symm

private lemma connection_kernel_compl (form : OneForm B) (hf : IsConnection B form)
    (p : B.total.Carrier) : IsCompl (vertical B p) (form p).ker := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · intro v hv hk
    obtain ⟨A, rfl⟩ := (projection_and_vertical B p).2.2 v hv
    change form p (fundamental B p A) = 0 at hk
    rw [hf.1] at hk
    rw [hk, map_zero]
  · intro v _
    rw [Submodule.mem_sup]
    refine ⟨fundamental B p (form p v), fundamental_mem_vertical B p _,
      v - fundamental B p (form p v), ?_, by abel⟩
    change form p (v - fundamental B p (form p v)) = 0
    rw [map_sub, hf.1, sub_self]

private lemma connection_eq_of_kernel {form other : OneForm B}
    (hf : IsConnection B form) (hg : IsConnection B other)
    (hk : ∀ p, (form p).ker = (other p).ker) : form = other := by
  apply ContMDiffSection.ext
  intro p
  ext v
  have hv : v - fundamental B p (form p v) ∈ (form p).ker := by
    change form p (v - fundamental B p (form p v)) = 0
    rw [map_sub, hf.1, sub_self]
  rw [hk p] at hv
  change other p (v - fundamental B p (form p v)) = 0 at hv
  rw [map_sub, hg.1, sub_eq_zero] at hv
  exact hv.symm

private lemma descend_adjointForm (form : AdjointFormLift B) (hf : IsAdjointForm B form) :
    ∃! descended : ∀ x : B.base.Carrier,
        TangentSpace Iₘ x → AdjointFiber B x,
      ∀ p v, descended (B.projection p) v =
        (Quot.mk _ (⟨p, rfl⟩, form p v) : AdjointFiber B (B.projection p)) := by
  choose s hs using B.surjective
  let descended (x : B.base.Carrier) (v : TangentSpace Iₘ x) : AdjointFiber B x :=
    Quot.mk _ (⟨s x, hs x⟩, form (s x) v)
  have hd (p : B.total.Carrier) (v : TangentSpace Iₘ (B.projection p)) :
      descended (B.projection p) v = Quot.mk _ (⟨p, rfl⟩, form p v) := by
    obtain ⟨g, hg⟩ := B.transitive (s (B.projection p)) p (hs (B.projection p))
    apply Quot.sound
    refine ⟨g, hg.symm, ?_⟩
    change form p v = adjoint B g⁻¹ (form (s (B.projection p)) v)
    exact (congrArg (fun q => form q v) hg).symm.trans (hf _ g v)
  refine ⟨descended, hd, ?_⟩
  intro other ho
  funext x v
  obtain ⟨p, rfl⟩ := B.surjective x
  exact (ho p v).trans (hd p v).symm

private def tensorialForms : Submodule ℝ (OneForm B) where
  carrier := {form | IsTensorial B form}
  zero_mem' := by
    constructor
    · intro p v _
      simp [ContMDiffSection.coe_zero]
    · intro p g v
      simp [ContMDiffSection.coe_zero]
  add_mem' := by
    intro form other hf ho
    change IsTensorial B form at hf
    change IsTensorial B other at ho
    constructor
    · intro p v hv
      change form p v + other p v = 0
      rw [hf.1 p v hv, ho.1 p v hv, add_zero]
    · intro p g v
      change form (B.rightAction p g) (rightDerivative B p g v) +
        other (B.rightAction p g) (rightDerivative B p g v) =
          adjoint B g⁻¹ (form p v + other p v)
      rw [map_add, hf.2, ho.2]
  smul_mem' := by
    intro a form hf
    change IsTensorial B form at hf
    constructor
    · intro p v hv
      change a • form p v = 0
      rw [hf.1 p v hv, smul_zero]
    · intro p g v
      change a • form (B.rightAction p g) (rightDerivative B p g v) =
        adjoint B g⁻¹ (a • form p v)
      rw [map_smul, hf.2]

private def adjointForms : Submodule ℝ (AdjointFormLift B) where
  carrier := {form | IsAdjointForm B form}
  zero_mem' := by
    intro p g v
    simp [ContMDiffSection.coe_zero]
  add_mem' := by
    intro form other hf ho p g v
    change IsAdjointForm B form at hf
    change IsAdjointForm B other at ho
    change form (B.rightAction p g) v + other (B.rightAction p g) v =
      adjoint B g⁻¹ (form p v + other p v)
    rw [map_add, hf, ho]
  smul_mem' := by
    intro a form hf p g v
    change IsAdjointForm B form at hf
    change a • form (B.rightAction p g) v = adjoint B g⁻¹ (a • form p v)
    rw [map_smul, hf]

private lemma tensorial_add_connection {a form : OneForm B}
    (ha : IsTensorial B a) (hf : IsConnection B form) : IsConnection B (a + form) := by
  constructor
  · intro p A
    change a p (fundamental B p A) + form p (fundamental B p A) = A
    rw [ha.1 p _ (fundamental_mem_vertical B p A), hf.1, zero_add]
  · intro p g v
    change a (B.rightAction p g) (rightDerivative B p g v) +
      form (B.rightAction p g) (rightDerivative B p g v) =
        adjoint B g⁻¹ (a p v + form p v)
    rw [map_add, ha.2, hf.2]

private lemma connection_sub_tensorial {form other : OneForm B}
    (hf : IsConnection B form) (ho : IsConnection B other) : IsTensorial B (form - other) := by
  constructor
  · intro p v hv
    obtain ⟨A, rfl⟩ := (projection_and_vertical B p).2.2 v hv
    change form p (fundamental B p A) - other p (fundamental B p A) = 0
    rw [hf.1, ho.1, sub_self]
  · intro p g v
    change form (B.rightAction p g) (rightDerivative B p g v) -
      other (B.rightAction p g) (rightDerivative B p g v) =
        adjoint B g⁻¹ (form p v - other p v)
    rw [map_sub, hf.2, ho.2]

@[instance_reducible] private def connectionTorsor (hex : ∃ f : OneForm B, IsConnection B f) :
    AddTorsor (tensorialForms B) {form : OneForm B // IsConnection B form} where
  vadd a f := ⟨a.val + f.val, tensorial_add_connection B a.property f.property⟩
  vsub f g := ⟨f.val - g.val, connection_sub_tensorial B f.property g.property⟩
  zero_vadd f := Subtype.ext (zero_add f.val)
  add_vadd a b f := Subtype.ext (add_assoc a.val b.val f.val)
  nonempty := by
    obtain ⟨f, hf⟩ := hex
    exact ⟨⟨f, hf⟩⟩
  vsub_vadd' f g := Subtype.ext (sub_add_cancel f.val g.val)
  vadd_vsub' a f := Subtype.ext (add_sub_cancel_right a.val f.val)

private lemma orbit_exp_derivative (exp : LieAlgebra B → B.group.Carrier)
    (he : ContMDiff 𝓘(ℝ, LieAlgebra B) I₉ ∞ exp) (hz : exp 0 = 1)
    (hd : ∀ A, mfderiv 𝓘(ℝ) I₉ (fun t : ℝ => exp (t • A)) 0 unitTangent = A)
    (p : B.total.Carrier) (A : LieAlgebra B) :
    mfderiv 𝓘(ℝ) Iₚ (fun t : ℝ => B.rightAction p (exp (t • A))) 0 unitTangent =
      fundamental B p A := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, LieAlgebra B) ∞ (fun t : ℝ => t • A) :=
    contMDiff_id.smul contMDiff_const
  have hc := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := I₉) (I'' := Iₚ)
    (0 : ℝ) (y := 1) ((smoothOrbit B p).mdifferentiableAt (by simp))
    ((he.comp hs).mdifferentiableAt (by simp)) (by simp [hz]) unitTangent
  exact hc.trans (congrArg (fundamental B p) (hd A))

open Bundle FiberBundle ContinuousLinearMap

private def connectionProjection (form : OneForm B) (p : B.total.Carrier) :
    TangentSpace Iₚ p →L[ℝ] TangentSpace Iₚ p :=
  ContinuousLinearMap.id ℝ _ - (fundamental B p).comp (form p)

private lemma connectionProjection_apply (form : OneForm B) (p : B.total.Carrier)
    (v : TangentSpace Iₚ p) :
    connectionProjection B form p v = v - fundamental B p (form p v) := rfl

private lemma smoothConnectionProjection (form : OneForm B) :
    ContMDiff Iₚ ((Iₚ).prod 𝓘(ℝ, B.total.Model →L[ℝ] B.total.Model)) ∞
      (fun p : B.total.Carrier =>
        (⟨p, connectionProjection B form p⟩ :
          TotalSpace (B.total.Model →L[ℝ] B.total.Model)
            (fun q : B.total.Carrier => TangentSpace Iₚ q →L[ℝ] TangentSpace Iₚ q))) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt B.total.Model (TangentSpace Iₚ) p
  let eg := trivializationAt B.group.Model (TangentSpace I₉) (1 : B.group.Carrier)
  have hw := (contMDiffAt_hom_bundle _).mp (form.contMDiff p)
  have hW : ContMDiffAt Iₚ 𝓘(ℝ, B.total.Model →L[ℝ] LieAlgebra B) ∞
      (fun q => (form q).comp (e.symmL ℝ q)) p := by
    simpa only [inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, id_comp] using hw.2
  have hF₀ := B.action_smooth.contMDiffAt.mfderiv B.rightAction
    (fun _ => (1 : B.group.Carrier)) (x₀ := p) (m := ∞) contMDiffAt_const (by simp)
  have hF₁ : ContMDiffAt Iₚ 𝓘(ℝ, B.group.Model →L[ℝ] B.total.Model) ∞
      (fun q => (e.continuousLinearMapAt ℝ q).comp
        ((fundamental B q).comp (eg.symmL ℝ 1))) p := by
    convert hF₀ using 1
    funext q
    exact congrArg₂ (fun x₀ x : B.total.Carrier =>
      ((trivializationAt B.total.Model (TangentSpace Iₚ) x₀).continuousLinearMapAt ℝ x).comp
        ((fundamental B q).comp (eg.symmL ℝ 1))) (B.action_one p).symm (B.action_one q).symm
  have hF : ContMDiffAt Iₚ 𝓘(ℝ, LieAlgebra B →L[ℝ] B.total.Model) ∞
      (fun q => (e.continuousLinearMapAt ℝ q).comp (fundamental B q)) p := by
    have h := hF₁.clm_comp (contMDiffAt_const (c := eg.continuousLinearMapAt ℝ 1))
    convert h using 1
    funext q
    ext v
    simp only [comp_apply, eg.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt' 1)]
  have hQ := (contMDiffAt_const (c := ContinuousLinearMap.id ℝ B.total.Model)).sub (hF.clm_comp hW)
  apply hQ.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' p)] with q hq
  ext v
  change (e.continuousLinearMapAt ℝ q) (connectionProjection B form q (e.symmL ℝ q v)) = _
  simp only [sub_apply, comp_apply, id_apply, connectionProjection_apply, map_sub,
    e.continuousLinearMapAt_symmL hq]

private lemma connection_horizontal (form : OneForm B) (hf : IsConnection B form) :
    IsHorizontal B (fun p => (form p).ker) := by
  let Q : TangentEndomorphism B := ⟨connectionProjection B form, smoothConnectionProjection B form⟩
  refine ⟨⟨Q, ?_⟩, connection_kernel_compl B form hf, ?_⟩
  · intro p
    have hQ (v : TangentSpace Iₚ p) : Q p v = v - fundamental B p (form p v) := rfl
    have hZero (v : TangentSpace Iₚ p) : form p (Q p v) = 0 := by
      rw [hQ, map_sub, hf.1, sub_self]
    have hId (v : TangentSpace Iₚ p) (hv : form p v = 0) : Q p v = v := by
      rw [hQ, hv, map_zero, sub_zero]
    refine ⟨?_, ?_, ?_⟩
    · ext v
      change (∃ w, Q p w = v) ↔ form p v = 0
      exact ⟨fun ⟨w, hw⟩ => hw ▸ hZero w, fun hv => ⟨v, hId v hv⟩⟩
    · ext v
      change Q p v = 0 ↔ v ∈ vertical B p
      constructor
      · intro hv
        rw [hQ, sub_eq_zero] at hv
        rw [hv]
        exact fundamental_mem_vertical B p _
      · intro hv
        obtain ⟨A, rfl⟩ := (projection_and_vertical B p).2.2 v hv
        rw [hQ, hf.1, sub_self]
    · ext v
      exact hId (Q p v) (hZero v)
  · intro p g
    ext v
    change (∃ w ∈ (form p).ker, rightDerivative B p g w = v) ↔
      form (B.rightAction p g) v = 0
    constructor
    · rintro ⟨w, hw, rfl⟩
      change form p w = 0 at hw
      rw [rightDerivative, hf.2, hw, map_zero]
    · intro hv
      have hpg : B.rightAction (B.rightAction p g) g⁻¹ = p := by
        simp [B.action_mul, B.action_one]
      refine ⟨rightDerivative B (B.rightAction p g) g⁻¹ v, ?_, ?_⟩
      · have h' := hf.2 (B.rightAction p g) g⁻¹ v
        rw [hv, map_zero] at h'
        exact (congrArg
          (fun q => form q (rightDerivative B (B.rightAction p g) g⁻¹ v)) hpg).symm.trans h'
      · have he : (fun q => B.rightAction q g) ∘ (fun q => B.rightAction q g⁻¹) = id := by
          funext q
          simp [B.action_mul, B.action_one]
        have h' := mfderiv_comp_apply_of_eq (B.rightAction p g)
          ((smoothRightTranslation B g).mdifferentiableAt (by simp))
          ((smoothRightTranslation B g⁻¹).mdifferentiableAt (by simp)) hpg v
        rw [he, mfderiv_id] at h'
        exact h'.symm

private lemma local_gauge_form (form : OneForm B) (U : TopologicalSpace.Opens B.base.Carrier)
    (s : ContMDiffMap Iₘ Iₚ U B.total.Carrier ∞) :
    ∃ A : LocalOneForm B U, ∀ x v, A x v = form (s x) (mfderiv Iₘ Iₚ s x v) := by
  let a (x : U) := (form (s x)).comp (mfderiv Iₘ Iₚ s x)
  refine ⟨⟨a, ?_⟩, fun _ _ => rfl⟩
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt B.total.Model (TangentSpace Iₚ) (s x)
  let eU := trivializationAt B.base.Model (TangentSpace Iₘ) x
  have hw := (contMDiffAt_hom_bundle _).mp (form.contMDiff (s x))
  have hW : ContMDiffAt Iₚ 𝓘(ℝ, B.total.Model →L[ℝ] LieAlgebra B) ∞
      (fun q => (form q).comp (e.symmL ℝ q)) (s x) := by
    simpa only [inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, id_comp] using hw.2
  have hD := s.contMDiff.contMDiffAt.mfderiv_const (m := ∞) (x₀ := x) (by simp)
  have hh := (hW.comp x s.contMDiff.contMDiffAt).clm_comp hD
  apply hh.congr_of_eventuallyEq
  have hnear : ∀ᶠ y in 𝓝 x, s y ∈ e.baseSet :=
    s.contMDiff.continuous.continuousAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' (s x)))
  filter_upwards [hnear] with y hy
  simp only [inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, id_comp]
  ext v
  change form (s y) (mfderiv Iₘ Iₚ s y (eU.symmL ℝ y v)) =
    form (s y) (e.symmL ℝ (s y) (e.continuousLinearMapAt ℝ (s y)
      (mfderiv Iₘ Iₚ s y (eU.symmL ℝ y v))))
  rw [e.symmL_continuousLinearMapAt hy]

private def composeWithVerticalProjection (form : OneForm B) (Q : TangentEndomorphism B) :
    OneForm B := by
  refine ⟨fun p => (form p).comp (ContinuousLinearMap.id ℝ _ - Q p), ?_⟩
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt B.total.Model (TangentSpace Iₚ) p
  have hw := (contMDiffAt_hom_bundle _).mp (form.contMDiff p)
  have hW : ContMDiffAt Iₚ 𝓘(ℝ, B.total.Model →L[ℝ] LieAlgebra B) ∞
      (fun q => (form q).comp (e.symmL ℝ q)) p := by
    simpa only [inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, id_comp] using hw.2
  have hQ := ((contMDiffAt_hom_bundle _).mp (Q.contMDiff p)).2
  have h := hW.clm_comp ((contMDiffAt_const (c := ContinuousLinearMap.id ℝ B.total.Model)).sub hQ)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' p)] with q hq
  simp only [inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, id_comp]
  ext v
  change form q (e.symmL ℝ q v - Q q (e.symmL ℝ q v)) =
    form q (e.symmL ℝ q (v - (e.continuousLinearMapAt ℝ q) (Q q (e.symmL ℝ q v))))
  rw [map_sub (e.symmL ℝ q), e.symmL_continuousLinearMapAt hq]

private lemma horizontal_connection (reference : OneForm B) (hRef : IsConnection B reference)
    (H : ∀ p : B.total.Carrier, Submodule ℝ (TangentSpace Iₚ p)) :
    IsHorizontal B H ↔ ∃! form : OneForm B, IsConnection B form ∧ ∀ p, (form p).ker = H p := by
  constructor
  · rintro ⟨⟨Q, hQ⟩, _, hInvariant⟩
    let form := composeWithVerticalProjection B reference Q
    have hForm (p : B.total.Carrier) (v : TangentSpace Iₚ p) :
        form p v = reference p (v - Q p v) := rfl
    have hFix (p : B.total.Carrier) (v : TangentSpace Iₚ p) (hv : v ∈ H p) : Q p v = v := by
      rw [← (hQ p).1] at hv
      obtain ⟨w, hw⟩ := hv
      have hi := DFunLike.congr_fun (hQ p).2.2 w
      change Q p (Q p w) = Q p w at hi
      rw [← hw]
      exact hi
    have hVert (p : B.total.Carrier) (v : TangentSpace Iₚ p) : v - Q p v ∈ vertical B p := by
      rw [← (hQ p).2.1]
      change Q p (v - Q p v) = 0
      have hi := DFunLike.congr_fun (hQ p).2.2 v
      change Q p (Q p v) = Q p v at hi
      rw [map_sub, hi, sub_self]
    have hComm (p : B.total.Carrier) (g : B.group.Carrier) (v : TangentSpace Iₚ p) :
        Q (B.rightAction p g) (rightDerivative B p g v) = rightDerivative B p g (Q p v) := by
      have hHor : rightDerivative B p g (Q p v) ∈ H (B.rightAction p g) := by
        rw [← hInvariant p g]
        exact ⟨Q p v, (hQ p).1 ▸ (show Q p v ∈ (Q p).range from ⟨v, rfl⟩), rfl⟩
      have hVer : rightDerivative B p g (v - Q p v) ∈ vertical B (B.rightAction p g) := by
        change mfderiv Iₚ Iₘ B.projection (B.rightAction p g)
          (rightDerivative B p g (v - Q p v)) = 0
        rw [projection_rightDerivative]
        exact hVert p v
      rw [← (hQ (B.rightAction p g)).2.1] at hVer
      change Q (B.rightAction p g) (rightDerivative B p g (v - Q p v)) = 0 at hVer
      rw [map_sub, map_sub, hFix _ _ hHor, sub_eq_zero] at hVer
      exact hVer
    have hf : IsConnection B form := by
      constructor
      · intro p A
        have hv := fundamental_mem_vertical B p A
        rw [← (hQ p).2.1] at hv
        change Q p (fundamental B p A) = 0 at hv
        rw [hForm, hv, sub_zero, hRef.1]
      · intro p g v
        change form (B.rightAction p g) (rightDerivative B p g v) = adjoint B g⁻¹ (form p v)
        rw [hForm, hForm, hComm, ← map_sub]
        exact hRef.2 p g _
    have hk (p : B.total.Carrier) : (form p).ker = H p := by
      ext v
      change form p v = 0 ↔ v ∈ H p
      rw [hForm]
      refine ⟨fun hv => ?_, fun hv => by rw [hFix p v hv, sub_self, map_zero]⟩
      obtain ⟨A, hA⟩ := (projection_and_vertical B p).2.2 _ (hVert p v)
      rw [← hA, hRef.1] at hv
      rw [hv, map_zero, eq_comm, sub_eq_zero] at hA
      rw [hA, ← (hQ p).1]
      exact ⟨v, rfl⟩
    refine ⟨form, ⟨hf, hk⟩, ?_⟩
    rintro other ⟨ho, hko⟩
    exact connection_eq_of_kernel B ho hf fun p => (hko p).trans (hk p).symm
  · rintro ⟨form, ⟨hf, hk⟩, _⟩
    have he : (fun p => (form p).ker) = H := funext hk
    rw [← he]
    exact connection_horizontal B form hf

private lemma pullback_symmL (p q : B.total.Carrier) (v : B.base.Model) :
    (trivializationAt B.base.Model (BaseTangent B) p).symmL ℝ q v =
      (trivializationAt B.base.Model (TangentSpace Iₘ) (B.projection p)).symmL ℝ
        (B.projection q) v := by
  let e := trivializationAt B.base.Model (TangentSpace Iₘ) (B.projection p)
  change (e.pullback B.projection).symmL ℝ q v = e.symmL ℝ (B.projection q) v
  by_cases h : B.projection q ∈ e.baseSet
  · rw [(e.pullback B.projection).symmL_apply h, e.symmL_apply h]
    exact congrArg (fun z : TotalSpace B.base.Model (BaseTangent B) =>
      (show B.base.Model from z.2)) ((e.pullback B.projection).mk_symm h v)
  · rw [(e.pullback B.projection).symmL_apply_of_notMem h, e.symmL_apply_of_notMem h]

private def pullbackOneForm (a : AdjointFormLift B) : OneForm B := by
  refine ⟨fun p => (a p).comp (mfderiv Iₚ Iₘ B.projection p), ?_⟩
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt B.base.Model (TangentSpace Iₘ) (B.projection p)
  let eP := trivializationAt B.total.Model (TangentSpace Iₚ) p
  have ha := (contMDiffAt_hom_bundle _).mp (a.contMDiff p)
  have hA : ContMDiffAt Iₚ 𝓘(ℝ, B.base.Model →L[ℝ] LieAlgebra B) ∞
      (fun q => (a q).comp ((trivializationAt B.base.Model (BaseTangent B) p).symmL ℝ q)) p := by
    simpa only [inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, id_comp] using ha.2
  have hD := B.projection.contMDiff.contMDiffAt.mfderiv_const (m := ∞) (x₀ := p) (by simp)
  apply (hA.clm_comp hD).congr_of_eventuallyEq
  have hnear : ∀ᶠ q in 𝓝 p, B.projection q ∈ e.baseSet :=
    B.projection.contMDiff.continuous.continuousAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' (B.projection p)))
  filter_upwards [hnear] with q hq
  simp only [inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, id_comp]
  ext v
  let w := mfderiv Iₚ Iₘ B.projection q (eP.symmL ℝ q v)
  change a q w =
    a q ((trivializationAt B.base.Model (BaseTangent B) p).symmL ℝ q
      (e.continuousLinearMapAt ℝ (B.projection q) w))
  rw [pullback_symmL, e.symmL_continuousLinearMapAt hq]

private def pullbackLinear : adjointForms B →ₗ[ℝ] tensorialForms B where
  toFun a := ⟨pullbackOneForm B a.val, by
    have ha : IsAdjointForm B a.val := a.property
    constructor
    · intro p v hv
      change mfderiv Iₚ Iₘ B.projection p v = 0 at hv
      change a.val p (mfderiv Iₚ Iₘ B.projection p v) = 0
      rw [hv, map_zero]
    · intro p g v
      change a.val (B.rightAction p g) (mfderiv Iₚ Iₘ B.projection (B.rightAction p g)
        (rightDerivative B p g v)) = adjoint B g⁻¹ (a.val p (mfderiv Iₚ Iₘ B.projection p v))
      rw [projection_rightDerivative]
      exact ha p g _⟩
  map_add' a b := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    ext v
    rfl
  map_smul' r a := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    ext v
    rfl

private lemma pullback_injective : Function.Injective (pullbackLinear B) := by
  intro a b h
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro p
  ext v
  obtain ⟨w, hw⟩ := (projection_and_vertical B p).1 v
  have hh := congrArg (fun a : tensorialForms B => a.val p w) h
  change a.val p (mfderiv Iₚ Iₘ B.projection p w) =
    b.val p (mfderiv Iₚ Iₘ B.projection p w) at hh
  simpa only [hw] using hh

private def tangentSplit (refForm : OneForm B) (hRef : IsConnection B refForm)
    (p : B.total.Carrier) :
    TangentSpace Iₚ p ≃L[ℝ] (BaseTangent B p × LieAlgebra B) := by
  let D := (mfderiv Iₚ Iₘ B.projection p).prod (refForm p)
  have hD : Function.Bijective D := by
    constructor
    · apply D.toLinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro v hv
      change (mfderiv Iₚ Iₘ B.projection p v, refForm p v) = (0, 0) at hv
      obtain ⟨A, rfl⟩ := (projection_and_vertical B p).2.2 v (congrArg Prod.fst hv)
      have hA := congrArg Prod.snd hv
      change refForm p (fundamental B p A) = 0 at hA
      rw [hRef.1] at hA
      rw [hA, map_zero]
    · rintro ⟨w, A⟩
      obtain ⟨v, hv⟩ := (projection_and_vertical B p).1 w
      refine ⟨v + fundamental B p (A - refForm p v), Prod.ext ?_ ?_⟩
      · have hF : mfderiv Iₚ Iₘ B.projection p (fundamental B p (A - refForm p v)) = 0 :=
          fundamental_mem_vertical B p _
        change mfderiv Iₚ Iₘ B.projection p (v + fundamental B p (A - refForm p v)) = w
        rw [map_add, hv, hF, add_zero]
      · change refForm p (v + fundamental B p (A - refForm p v)) = A
        rw [map_add, hRef.1]
        abel
  have : FiniteDimensional ℝ (TangentSpace Iₚ p) := B.total.finiteDimensional
  exact (LinearEquiv.ofBijective D.toLinearMap hD).toContinuousLinearEquiv

private def liftTangent (refForm : OneForm B) (hRef : IsConnection B refForm)
    (p : B.total.Carrier) :
    BaseTangent B p →L[ℝ] TangentSpace Iₚ p :=
  (tangentSplit B refForm hRef p).symm.toContinuousLinearMap.comp (inl ℝ _ _)

private lemma liftTangent_rightInverse (refForm : OneForm B) (hRef : IsConnection B refForm)
    (p : B.total.Carrier) (v : BaseTangent B p) :
    mfderiv Iₚ Iₘ B.projection p (liftTangent B refForm hRef p v) = v :=
  congrArg Prod.fst ((tangentSplit B refForm hRef p).apply_symm_apply (v, 0))

private lemma tensorial_eq_on_lifts (a : OneForm B) (ha : IsTensorial B a)
    (p : B.total.Carrier) (v w : TangentSpace Iₚ p)
    (h : mfderiv Iₚ Iₘ B.projection p v = mfderiv Iₚ Iₘ B.projection p w) : a p v = a p w := by
  have hv : v - w ∈ vertical B p := by
    change mfderiv Iₚ Iₘ B.projection p (v - w) = 0
    rw [map_sub, h, sub_self]
  have he := ha.1 p (v - w) hv
  rwa [map_sub, sub_eq_zero] at he

private def liftTensorialForm (refForm : OneForm B) (hRef : IsConnection B refForm)
    (a : OneForm B) : AdjointFormLift B := by
  let a' (p : B.total.Carrier) := (a p).comp (liftTangent B refForm hRef p)
  refine ⟨a', ?_⟩
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt B.base.Model (TangentSpace Iₘ) (B.projection p)
  let eP := trivializationAt B.total.Model (TangentSpace Iₚ) p
  let coords (q : B.total.Carrier) := inTangentCoordinates Iₚ Iₘ id B.projection
    (mfderiv Iₚ Iₘ B.projection) p q
  let refCoords (q : B.total.Carrier) := (refForm q).comp (eP.symmL ℝ q)
  let aCoords (q : B.total.Carrier) := (a q).comp (eP.symmL ℝ q)
  let D (q : B.total.Carrier) := (coords q).prod (refCoords q)
  have hCoord : ContMDiffAt Iₚ 𝓘(ℝ, B.total.Model →L[ℝ] B.base.Model) ∞ coords p :=
    B.projection.contMDiff.contMDiffAt.mfderiv_const (m := ∞) (x₀ := p) (by simp)
  have hRefCoord : ContMDiffAt Iₚ 𝓘(ℝ, B.total.Model →L[ℝ] LieAlgebra B) ∞ refCoords p := by
    simpa only [inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, id_comp] using
      ((contMDiffAt_hom_bundle _).mp (refForm.contMDiff p)).2
  have ha : ContMDiffAt Iₚ 𝓘(ℝ, B.total.Model →L[ℝ] LieAlgebra B) ∞ aCoords p := by
    simpa only [inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, id_comp] using
      ((contMDiffAt_hom_bundle _).mp (a.contMDiff p)).2
  have hD : ContMDiffAt Iₚ
      𝓘(ℝ, B.total.Model →L[ℝ] (B.base.Model × LieAlgebra B)) ∞ D p := by
    exact (hCoord.clm_prodMap hRefCoord).clm_comp (contMDiffAt_const
      (c := (ContinuousLinearMap.id ℝ B.total.Model).prod (ContinuousLinearMap.id ℝ B.total.Model)))
  have hNear : ∀ᶠ q in 𝓝 p, B.projection q ∈ e.baseSet :=
    B.projection.contMDiff.continuous.continuousAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' (B.projection p)))
  have hInv (q : B.total.Carrier) (hq : B.projection q ∈ e.baseSet) (hqP : q ∈ eP.baseSet) :
      (D q).IsInvertible := by
    refine ⟨(eP.continuousLinearEquivAt ℝ q hqP).symm.trans
      ((tangentSplit B refForm hRef q).trans
        ((e.continuousLinearEquivAt ℝ (B.projection q) hq).prodCongr
          (ContinuousLinearEquiv.refl ℝ (LieAlgebra B)))), ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      Trivialization.symm_continuousLinearEquivAt_eq]
    change ((e.continuousLinearEquivAt ℝ (B.projection q) hq)
      (mfderiv Iₚ Iₘ B.projection q (eP.symmL ℝ q v)), refForm q (eP.symmL ℝ q v)) = _
    rw [Trivialization.coe_continuousLinearEquivAt_eq]
    rfl
  have : CompleteSpace B.total.Model := FiniteDimensional.completeSpace ℝ B.total.Model
  have hi := (hInv p (mem_baseSet_trivializationAt' (B.projection p))
    (mem_baseSet_trivializationAt' p)).contDiffAt_map_inverse (n := ∞)
  have hSmooth := ha.clm_comp ((hi.comp_contMDiffAt hD).clm_comp
    (contMDiffAt_const (c := inl ℝ B.base.Model (LieAlgebra B))))
  apply hSmooth.congr_of_eventuallyEq
  filter_upwards [hNear, eP.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' p)] with q hq hqP
  simp only [inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, id_comp]
  ext v
  rw [comp_apply, pullback_symmL]
  let w := liftTangent B refForm hRef q (e.symmL ℝ (B.projection q) v)
  have hInvVal : (D q).inverse (v, 0) = eP.continuousLinearMapAt ℝ q w := by
    apply (hInv q hq hqP).inverse_apply_eq.mpr
    change _ = (e.continuousLinearMapAt ℝ (B.projection q)
        (mfderiv Iₚ Iₘ B.projection q (eP.symmL ℝ q (eP.continuousLinearMapAt ℝ q w))),
      refForm q (eP.symmL ℝ q (eP.continuousLinearMapAt ℝ q w)))
    rw [eP.symmL_continuousLinearMapAt hqP, liftTangent_rightInverse,
      e.continuousLinearMapAt_symmL hq]
    exact (congrArg (fun A : LieAlgebra B => (v, A))
      (congrArg Prod.snd ((tangentSplit B refForm hRef q).apply_symm_apply
        (e.symmL ℝ (B.projection q) v, 0)))).symm
  change a q w = a q (eP.symmL ℝ q ((D q).inverse (v, 0)))
  rw [hInvVal, eP.symmL_continuousLinearMapAt hqP]

private lemma pullback_surjective (refForm : OneForm B) (hRef : IsConnection B refForm) :
    Function.Surjective (pullbackLinear B) := by
  intro a
  have ha : IsTensorial B a.val := a.property
  let w := liftTensorialForm B refForm hRef a.val
  have hW : IsAdjointForm B w := by
    intro p g v
    change a.val (B.rightAction p g) (liftTangent B refForm hRef (B.rightAction p g) v) =
      adjoint B g⁻¹ (a.val p (liftTangent B refForm hRef p v))
    rw [← ha.2]
    apply tensorial_eq_on_lifts B a.val ha
    change _ = mfderiv Iₚ Iₘ B.projection (B.rightAction p g)
      (rightDerivative B p g (liftTangent B refForm hRef p v))
    rw [projection_rightDerivative, liftTangent_rightInverse, liftTangent_rightInverse]
  refine ⟨⟨w, hW⟩, ?_⟩
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro p
  ext v
  apply tensorial_eq_on_lifts B a.val ha
  exact liftTangent_rightInverse B refForm hRef p _

private def localConnection
    (ψ : OpenPartialHomeomorph B.total.Carrier (B.base.Carrier × B.group.Carrier))
    (p : B.total.Carrier) : TangentSpace Iₚ p →L[ℝ] LieAlgebra B :=
  mfderiv Iₚ I₉ (fun q => (ψ p).2⁻¹ * (ψ q).2) p

private lemma localConnection_smooth
    (ψ : OpenPartialHomeomorph B.total.Carrier (B.base.Carrier × B.group.Carrier))
    (hψ : ContMDiffOn Iₚ ((Iₘ).prod I₉) ∞ ψ ψ.source) :
    ContMDiffOn Iₚ ((Iₚ).prod 𝓘(ℝ, B.total.Model →L[ℝ] LieAlgebra B)) ∞
      (fun p : B.total.Carrier => (⟨p, localConnection B ψ p⟩ :
        TotalSpace (B.total.Model →L[ℝ] LieAlgebra B)
          (fun q : B.total.Carrier => TangentSpace Iₚ q →L[ℝ] LieAlgebra B))) ψ.source := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt B.total.Model (TangentSpace Iₚ) p
  let eG := trivializationAt B.group.Model (TangentSpace I₉) (1 : B.group.Carrier)
  have hρ : ContMDiffAt Iₚ I₉ ∞ (fun q => (ψ q).2) p :=
    contMDiffAt_snd.comp p (hψ.contMDiffAt (ψ.open_source.mem_nhds hp))
  have h₁ : ContMDiffAt ((Iₚ).prod Iₚ) I₉ ∞
      (fun z : B.total.Carrier × B.total.Carrier => (ψ z.1).2) (p, p) :=
    ContMDiffAt.comp (g := fun q : B.total.Carrier => (ψ q).2) (f := Prod.fst)
      (p, p) hρ contMDiffAt_fst
  have h₂ : ContMDiffAt ((Iₚ).prod Iₚ) I₉ ∞
      (fun z : B.total.Carrier × B.total.Carrier => (ψ z.2).2) (p, p) :=
    ContMDiffAt.comp (g := fun q : B.total.Carrier => (ψ q).2) (f := Prod.snd)
      (p, p) hρ contMDiffAt_snd
  have hD := (h₁.inv.mul h₂).mfderiv (fun q r => (ψ q).2⁻¹ * (ψ r).2)
    id (m := ∞) contMDiffAt_id (by simp)
  have hC : ContMDiffAt Iₚ 𝓘(ℝ, B.total.Model →L[ℝ] B.group.Model) ∞
      (fun q => (eG.continuousLinearMapAt ℝ 1).comp
        ((localConnection B ψ q).comp (e.symmL ℝ q))) p := by
    convert hD using 1
    funext q
    exact congrArg₂ (fun x₀ x : B.group.Carrier =>
      ((trivializationAt B.group.Model (TangentSpace I₉) x₀).continuousLinearMapAt ℝ x).comp
        ((localConnection B ψ q).comp (e.symmL ℝ q)))
      (inv_mul_cancel _).symm (inv_mul_cancel _).symm
  have h := (contMDiffAt_const (c := eG.symmL ℝ 1)).clm_comp hC
  convert h using 1
  funext q
  simp only [inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, id_comp]
  ext v
  exact (eG.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt' 1) _).symm

private lemma localConnection_properties
    (ψ : OpenPartialHomeomorph B.total.Carrier (B.base.Carrier × B.group.Carrier))
    (hψ : ContMDiffOn Iₚ ((Iₘ).prod I₉) ∞ ψ ψ.source)
    (hsource : ∀ p ∈ ψ.source, ∀ g, B.rightAction p g ∈ ψ.source)
    (hact : ∀ p ∈ ψ.source, ∀ g, (ψ (B.rightAction p g)).2 = (ψ p).2 * g)
    (p : B.total.Carrier) (hp : p ∈ ψ.source) :
    (∀ A, localConnection B ψ p (fundamental B p A) = A) ∧
      ∀ g v, localConnection B ψ (B.rightAction p g) (rightDerivative B p g v) =
        adjoint B g⁻¹ (localConnection B ψ p v) := by
  have hD (q : B.total.Carrier) (hq : q ∈ ψ.source) :
      MDifferentiableAt Iₚ I₉ (fun r => (ψ q).2⁻¹ * (ψ r).2) q := by
    have hr : ContMDiffAt Iₚ I₉ ∞ (fun r => (ψ r).2) q :=
      contMDiffAt_snd.comp q (hψ.contMDiffAt (ψ.open_source.mem_nhds hq))
    exact (contMDiffAt_const.mul hr).mdifferentiableAt (by simp)
  constructor
  · intro A
    have he : (fun r => (ψ p).2⁻¹ * (ψ r).2) ∘ B.rightAction p = id := by
      funext g
      simp [Function.comp_apply, hact p hp]
    have hc := mfderiv_comp_apply_of_eq (I := I₉) (I' := Iₚ) (I'' := I₉)
      (x := (1 : B.group.Carrier)) (hD p hp) ((smoothOrbit B p).mdifferentiableAt (by simp))
      (B.action_one p) A
    rw [he, mfderiv_id] at hc
    exact hc.symm
  · intro g v
    let q := B.rightAction p g
    have he : (fun r => (ψ q).2⁻¹ * (ψ r).2) ∘ (fun r => B.rightAction r g)
        =ᶠ[𝓝 p] (fun h => g⁻¹ * h * (g⁻¹)⁻¹) ∘ (fun r => (ψ p).2⁻¹ * (ψ r).2) :=
      Filter.Eventually.mono (ψ.open_source.mem_nhds hp) fun r hr => by
        simp [q, Function.comp_apply, hact p hp, hact r hr, mul_assoc]
    have hl := mfderiv_comp_apply (I := Iₚ) (I' := Iₚ) (I'' := I₉) p
      (hD q (hsource p hp g)) ((smoothRightTranslation B g).mdifferentiableAt (by simp)) v
    have hr := mfderiv_comp_apply_of_eq (I := Iₚ) (I' := I₉) (I'' := I₉) p (y := 1)
      ((smoothConjugation B g⁻¹).mdifferentiableAt (by simp)) (hD p hp) (inv_mul_cancel _) v
    rw [he.mfderiv_eq] at hl
    exact hl.symm.trans hr

open scoped BigOperators
open Function Set

private lemma exists_connection : ∃ form : OneForm B, IsConnection B form := by
  classical
  choose U hOpen hCover ψ hSource _ hSmooth _ _ hAct using B.locally_trivial
  have : LocallyCompactSpace B.base.Model := inferInstance
  have : LocallyCompactSpace B.base.Carrier :=
    ChartedSpace.locallyCompactSpace B.base.Model B.base.Carrier
  obtain ⟨partition, hPart⟩ := SmoothPartitionOfUnity.exists_isSubordinate Iₘ
    isClosed_univ U hOpen (fun x _ => mem_iUnion_of_mem x (hCover x))
  let w (i : B.base.Carrier) (p : B.total.Carrier) := partition i (B.projection p)
  let part (i : B.base.Carrier) (p : B.total.Carrier) := w i p • localConnection B (ψ i) p
  have hW (p : B.total.Carrier) (g : B.group.Carrier) (i : B.base.Carrier) :
      w i (B.rightAction p g) = w i p := congrArg (partition i) (B.preserves_fibers p g)
  have hSupport (i : B.base.Carrier) : tsupport (w i) ⊆ (ψ i).source := by
    rw [hSource i]
    refine Subset.trans ?_ (preimage_mono (hPart i))
    exact closure_minimal (fun p hp => subset_closure hp)
      (isClosed_closure.preimage B.projection.contMDiff.continuous)
  have hLoc : LocallyFinite (fun i => support (w i)) :=
    partition.locallyFinite.preimage_continuous B.projection.contMDiff.continuous
  have hPartLoc : LocallyFinite (fun i => {p | part i p ≠ 0}) :=
    hLoc.subset fun i p hp hw => hp (by simp [part, show w i p = 0 from hw])
  have hPartSmooth (i : B.base.Carrier) :
      ContMDiff Iₚ ((Iₚ).prod 𝓘(ℝ, B.total.Model →L[ℝ] LieAlgebra B)) ∞
        (fun p : B.total.Carrier => (⟨p, part i p⟩ :
          TotalSpace (B.total.Model →L[ℝ] LieAlgebra B)
            (fun q : B.total.Carrier => TangentSpace Iₚ q →L[ℝ] LieAlgebra B))) := by
    have hw := (partition i).contMDiff.comp B.projection.contMDiff
    exact hw.contMDiffOn.smul_section_of_tsupport (ψ i).open_source (hSupport i)
      (localConnection_smooth B (ψ i) (hSmooth i))
  let form : OneForm B := ⟨fun p => ∑ᶠ i, part i p,
    ContMDiff.finsum_section_of_locallyFinite hPartLoc hPartSmooth⟩
  let indices (p : B.total.Carrier) : Finset B.base.Carrier :=
    (hLoc.point_finite p).toFinset
  have hMem (p : B.total.Carrier) (i : B.base.Carrier) : i ∈ indices p ↔ w i p ≠ 0 :=
    Set.Finite.mem_toFinset _
  have hSum (p : B.total.Carrier) : ∑ i ∈ indices p, w i p = 1 := by
    rw [← finsum_eq_sum_of_support_subset (w · p) (fun i hi => (hMem p i).mpr hi)]
    exact partition.sum_eq_one (mem_univ (B.projection p))
  have hEval (p : B.total.Carrier) (v : TangentSpace Iₚ p) :
      form p v = ∑ i ∈ indices p, w i p • localConnection B (ψ i) p v := by
    change (∑ᶠ i, part i p) v = _
    rw [finsum_eq_sum_of_support_subset (part · p), sum_apply]
    · rfl
    · intro i hi
      apply (hMem p i).mpr
      exact fun hw => hi (by simp [part, hw])
  have hLocal (p : B.total.Carrier) (i : B.base.Carrier) (hi : i ∈ indices p) :=
    localConnection_properties B (ψ i) (hSmooth i)
      (fun q hq g => by
        rw [hSource i] at hq ⊢
        exact show B.projection (B.rightAction q g) ∈ U i from
          (B.preserves_fibers q g).symm ▸ hq)
      (fun q hq g => congrArg Prod.snd (hAct i q hq g))
      p (hSupport i (subset_closure ((hMem p i).mp hi)))
  refine ⟨form, ?_, ?_⟩
  · intro p A
    rw [hEval]
    calc
      _ = ∑ i ∈ indices p, w i p • A :=
        Finset.sum_congr rfl fun i hi => congrArg (w i p • ·) ((hLocal p i hi).1 A)
      _ = A := by rw [← Finset.sum_smul, hSum, one_smul]
  · intro p g v
    have hI : indices (B.rightAction p g) = indices p := by
      ext i
      rw [hMem, hMem, hW]
    change form (B.rightAction p g) (rightDerivative B p g v) = adjoint B g⁻¹ (form p v)
    rw [hEval, hEval, hI, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hW, (hLocal p i hi).2, map_smul]

private lemma invariantField_contMDiff (A : LieAlgebra B) :
    ContMDiff I₉ ((I₉).tangent) 1
      (fun g : B.group.Carrier => (⟨g, mulInvariantVectorField A g⟩ :
        TangentBundle I₉ B.group.Carrier)) := by
  have : LieGroup I₉ (minSmoothness ℝ 3) B.group.Carrier :=
    LieGroup.of_le (by simp : minSmoothness ℝ 3 ≤ ∞)
  exact (contMDiff_mulInvariantVectorField (I := I₉) A).of_le (by simp)

private lemma leftTranslate_derivative (A : LieAlgebra B) (g : B.group.Carrier)
    (c : ℝ → B.group.Carrier) (t : ℝ)
    (hc : HasMFDerivAt 𝓘(ℝ) I₉ c t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField A (c t)))) :
    HasMFDerivAt 𝓘(ℝ) I₉ ((g * ·) ∘ c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField A (g * c t))) := by
  have h := (mdifferentiableAt_mul_left (I := I₉) (a := g) (b := c t)).hasMFDerivAt.comp t hc
  have hl : (fun k : B.group.Carrier => (g * c t) * k) =
      (fun k => g * k) ∘ (fun k => c t * k) := by
    funext k
    exact mul_assoc _ _ _
  have he := mfderiv_comp_apply_of_eq (I := I₉) (I' := I₉) (I'' := I₉)
    (x := (1 : B.group.Carrier)) (mdifferentiableAt_mul_left (a := g))
    (mdifferentiableAt_mul_left (a := c t)) (mul_one _) A
  rw [← hl] at he
  have hLinear : (mfderiv I₉ I₉ (g * ·) (c t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField A (c t))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField A (g * c t)) := by
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv I₉ I₉ (g * ·) (c t) (v • mulInvariantVectorField A (c t)) =
      v • mulInvariantVectorField A (g * c t)
    rw [map_smul]
    exact congrArg (v • ·) he.symm
  rw [← hLinear]
  exact h

private lemma invariantField_integralCurve (A : LieAlgebra B) :
    ∃ c : ℝ → B.group.Carrier, c 0 = 1 ∧ IsMIntegralCurve c (mulInvariantVectorField A) := by
  have : CompleteSpace B.group.Model := FiniteDimensional.completeSpace ℝ _
  have hs := invariantField_contMDiff B A
  obtain ⟨c, hc0, hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (I := I₉) (x₀ := (1 : B.group.Carrier)) 0 hs.contMDiffAt
  obtain ⟨s, hS, hC⟩ := isMIntegralCurveAt_iff.mp hc
  obtain ⟨ε, hε, hSub⟩ := Metric.mem_nhds_iff.mp hS
  have hI : Ioo (-ε) ε ⊆ s := by simpa [Real.ball_eq_Ioo] using hSub
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn hs hε _ 1
  intro g
  refine ⟨(g * ·) ∘ c, by simp [hc0], ?_⟩
  intro t ht
  have hS' : s ∈ 𝓝 t := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hI
  exact (leftTranslate_derivative B A g c t
    ((hC t (hI ht)).hasMFDerivAt hS')).hasMFDerivWithinAt

private def lieExponential : LieAlgebra B → B.group.Carrier :=
  fun A => (invariantField_integralCurve B A).choose 1

private lemma lieExponential_curve (A : LieAlgebra B) :
    (fun t : ℝ => lieExponential B (t • A)) = (invariantField_integralCurve B A).choose := by
  let c (D : LieAlgebra B) := (invariantField_integralCurve B D).choose
  have hc₀ (D : LieAlgebra B) : c D 0 = 1 :=
    (invariantField_integralCurve B D).choose_spec.1
  have hc (D : LieAlgebra B) : IsMIntegralCurve (c D) (mulInvariantVectorField D) :=
    (invariantField_integralCurve B D).choose_spec.2
  funext t
  have ht := (hc A).comp_mul t
  rw [← mulInvariantVectorField_smul] at ht
  have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (invariantField_contMDiff B (t • A)) (hc (t • A)) ht (by simp [hc₀])
  change c (t • A) 1 = c A t
  simpa only [Function.comp_apply, one_mul] using congrFun he 1

private lemma lieExponential_zero : lieExponential B 0 = 1 := by
  have h := congrFun (lieExponential_curve B 0) 0
  rw [zero_smul] at h
  exact h.trans (invariantField_integralCurve B 0).choose_spec.1

private lemma lieExponential_add (A : LieAlgebra B) (s t : ℝ) :
    lieExponential B ((s + t) • A) = lieExponential B (s • A) * lieExponential B (t • A) := by
  let c := (invariantField_integralCurve B A).choose
  obtain ⟨hc₀, hc⟩ := (invariantField_integralCurve B A).choose_spec
  change c 0 = 1 at hc₀
  change IsMIntegralCurve c (mulInvariantVectorField A) at hc
  have hs := hc.comp_add s
  have ht : IsMIntegralCurve ((c s * ·) ∘ c) (mulInvariantVectorField A) :=
    fun r => leftTranslate_derivative B A (c s) c r (hc r)
  have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (invariantField_contMDiff B A) hs ht (by simp [hc₀])
  have h (r : ℝ) : lieExponential B (r • A) = c r :=
    congrFun (lieExponential_curve B A) r
  simpa only [h, Function.comp_apply, add_comm t s] using congrFun he t

private lemma lieExponential_derivative (A : LieAlgebra B) :
    mfderiv 𝓘(ℝ) I₉ (fun t : ℝ => lieExponential B (t • A)) 0 unitTangent = A := by
  rw [lieExponential_curve]
  let c := (invariantField_integralCurve B A).choose
  have hc := (invariantField_integralCurve B A).choose_spec.2 0
  have h := DFunLike.congr_fun hc.mfderiv unitTangent
  change mfderiv 𝓘(ℝ) I₉ c 0 unitTangent = (1 : ℝ) • mulInvariantVectorField A (c 0) at h
  have h0 : c 0 = 1 := (invariantField_integralCurve B A).choose_spec.1
  rw [h0, one_smul] at h
  have he : (fun g : B.group.Carrier => (1 : B.group.Carrier) * g) = id := by
    funext g
    simp
  rw [mulInvariantVectorField, he, mfderiv_id] at h
  exact h

private lemma invariantSection_smooth :
    ContMDiff ((I₉).prod 𝓘(ℝ, LieAlgebra B)) (I₉).tangent ∞
      (fun z : B.group.Carrier × LieAlgebra B =>
        (⟨z.1, mulInvariantVectorField z.2 z.1⟩ : TangentBundle I₉ B.group.Carrier)) := by
  have hfib : ContMDiff 𝓘(ℝ, LieAlgebra B) (I₉).tangent ∞
      (fun a : LieAlgebra B => (⟨1, a⟩ : TangentBundle I₉ B.group.Carrier)) := by
    intro a
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_const, ?_⟩
    have he : (fun b : LieAlgebra B => (trivializationAt B.group.Model (TangentSpace I₉)
        (1 : B.group.Carrier) ⟨1, b⟩).2) = fun b => b := by
      funext b
      rw [TangentBundle.trivializationAt_apply]
      exact tangentCoordChange_self (I := I₉) (mem_extChartAt_source (I := I₉) _)
    exact he ▸ contMDiffAt_id
  have hT : ContMDiff ((I₉).prod I₉).tangent (I₉).tangent ∞
      (tangentMap ((I₉).prod I₉) I₉ (fun p : B.group.Carrier × B.group.Carrier => p.1 * p.2)) :=
    (contMDiff_mul I₉ ∞).contMDiff_tangentMap (by simp)
  have hF₁ : ContMDiff ((I₉).prod 𝓘(ℝ, LieAlgebra B)) ((I₉).tangent.prod (I₉).tangent) ∞
      (fun z : B.group.Carrier × LieAlgebra B =>
        ((⟨z.1, 0⟩ : TangentBundle I₉ B.group.Carrier),
          (⟨1, z.2⟩ : TangentBundle I₉ B.group.Carrier))) :=
    ((contMDiff_zeroSection ℝ (TangentSpace I₉)).comp contMDiff_fst).prodMk
      (hfib.comp contMDiff_snd)
  have hF₂ := contMDiff_equivTangentBundleProd_symm (I := I₉) (M := B.group.Carrier)
    (I' := I₉) (M' := B.group.Carrier) (n := ∞)
  have M : (∞ : ℕ∞ω) ≠ 0 := by simp
  convert! (hT.comp hF₂).comp hF₁ with z
  · simp
  · simp only [Function.comp_apply, tangentMap]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I₉ ∞).mdifferentiableAt M)]
    simp +instances [mulInvariantVectorField]
    rfl

/-- The left invariant vector field of `A`, written in the chart at the identity. -/
private def coordinateField (z : B.group.Model × LieAlgebra B) : B.group.Model :=
  tangentCoordChange I₉ ((extChartAt I₉ (1 : B.group.Carrier)).symm z.1) 1
    ((extChartAt I₉ (1 : B.group.Carrier)).symm z.1)
    (mulInvariantVectorField z.2 ((extChartAt I₉ (1 : B.group.Carrier)).symm z.1))

private lemma coordinateField_contDiffOn :
    ContDiffOn ℝ ∞ (coordinateField B)
      ((extChartAt I₉ (1 : B.group.Carrier)).target ×ˢ Set.univ) := by
  set φ := extChartAt I₉ (1 : B.group.Carrier)
  have hin : ContMDiffOn 𝓘(ℝ, B.group.Model × LieAlgebra B) ((I₉).prod 𝓘(ℝ, LieAlgebra B)) ∞
      (fun z : B.group.Model × LieAlgebra B => (φ.symm z.1, z.2)) (φ.target ×ˢ Set.univ) :=
    ((contMDiffOn_extChartAt_symm 1).comp
      (contDiff_fst.contMDiff.contMDiffOn (s := φ.target ×ˢ Set.univ))
      (fun _ hz => hz.1)).prodMk contDiff_snd.contMDiff.contMDiffOn
  have hsec := (invariantSection_smooth B).comp_contMDiffOn hin
  have hchart := contMDiffOn_extChartAt (I := (I₉).tangent) (n := ∞)
    (x := (⟨1, 0⟩ : TangentBundle I₉ B.group.Carrier))
  have hcomp := hchart.comp hsec (fun z hz => by
    simp only [Set.mem_preimage, Function.comp_apply, TangentBundle.mem_chart_source_iff]
    rw [← extChartAt_source I₉]
    exact φ.map_target hz.1)
  have hsnd := contDiff_snd.contMDiff.comp_contMDiffOn hcomp
  exact (contMDiffOn_iff_contDiffOn.mp hsnd).congr (fun _ _ => rfl)

private lemma coordinateField_zero (x : B.group.Model) : coordinateField B (x, 0) = 0 := by
  have h (g : B.group.Carrier) : mulInvariantVectorField (0 : LieAlgebra B) g = 0 :=
    (mfderiv I₉ I₉ (g * ·) 1).map_zero
  change tangentCoordChange I₉ _ 1 _ (mulInvariantVectorField (0 : LieAlgebra B) _) = 0
  rw [h, map_zero]

private lemma lieExponential_eventually_smooth (m : ℕ) :
    ∀ᶠ a in 𝓝 (0 : LieAlgebra B),
      ContMDiffAt 𝓘(ℝ, LieAlgebra B) I₉ m (lieExponential B) a := by
  have : FiniteDimensional ℝ (LieAlgebra B) := B.group.finiteDimensional
  have : ProperSpace (LieAlgebra B) := FiniteDimensional.proper_real _
  have : ProperSpace B.group.Model := FiniteDimensional.proper_real _
  set φ := extChartAt I₉ (1 : B.group.Carrier)
  set c₀ := φ 1
  have hopen : IsOpen φ.target := isOpen_extChartAt_target 1
  have hc₀ : c₀ ∈ φ.target := mem_extChartAt_target 1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c₀ hc₀
  let χ : ContDiffBump c₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let fhat : B.group.Model × LieAlgebra B → B.group.Model := fun z =>
    χ (c₀ + z.1) • coordinateField B (c₀ + z.1, z.2)
  have hshift : ContDiff ℝ ∞ (fun z : B.group.Model × LieAlgebra B => (c₀ + z.1, z.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hfhat : ContDiff ℝ ∞ fhat := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : c₀ + z.1 ∈ φ.target
    · have hcf : ContDiffAt ℝ ∞ (coordinateField B) (c₀ + z.1, z.2) :=
        (coordinateField_contDiffOn B).contDiffAt
          (prod_mem_nhds (hopen.mem_nhds hz) Filter.univ_mem)
      exact (χ.contDiff.contDiffAt.comp z (contDiffAt_const.add contDiffAt_fst)).smul
        (ContDiffAt.comp (g := coordinateField B) z hcf hshift.contDiffAt)
    · have hz' : c₀ + z.1 ∉ Metric.closedBall c₀ (r / 2) := fun h =>
        hz (hball (lt_of_le_of_lt (Metric.mem_closedBall.mp h) (by linarith)))
      have hopen' : IsOpen {w : B.group.Model × LieAlgebra B |
          c₀ + w.1 ∉ Metric.closedBall c₀ (r / 2)} :=
        (Metric.isClosed_closedBall.preimage (continuous_const.add continuous_fst)).isOpen_compl
      have hev : fhat =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hopen'.mem_nhds hz'] with w hw
        have h0 : χ (c₀ + w.1) = 0 :=
          image_eq_zero_of_notMem_tsupport (by rwa [χ.tsupport_eq])
        simp [fhat, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hzero : ∀ x, fhat (x, 0) = 0 := fun x => by
    simp only [fhat, coordinateField_zero, smul_zero]
  obtain ⟨y, hsmall, hsol, hsmooth⟩ := ode_parameter_smooth fhat hfhat hzero
  have hgood : ∀ᶠ a in 𝓝 (0 : LieAlgebra B),
      lieExponential B a = φ.symm (c₀ + y a 1) ∧ c₀ + y a 1 ∈ φ.target := by
    filter_upwards [hsmall (r / 4) (by positivity), hsol] with a ha hs
    obtain ⟨hy0, hder⟩ := hs
    have hin (t : ℝ) (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
        c₀ + y a t ∈ Metric.closedBall c₀ (r / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (ha t ht).le
    have htarget (t : ℝ) (ht : t ∈ Set.Icc (-2 : ℝ) 2) : c₀ + y a t ∈ φ.target :=
      hball (lt_of_le_of_lt (Metric.mem_closedBall.mp (hin t ht)) (by linarith))
    let z : ℝ → B.group.Model := fun t => c₀ + y a t
    have hcurve : IsMIntegralCurveOn (fun t => φ.symm (z t)) (mulInvariantVectorField a)
        (Set.Ioo (-2) 2) := by
      intro t ht
      have htI : t ∈ Set.Icc (-2 : ℝ) 2 := Set.Ioo_subset_Icc_self ht
      have hzt : z t ∈ φ.target := htarget t htI
      let xₜ := φ.symm (z t)
      have h : HasDerivAt z (tangentCoordChange I₉ xₜ 1 xₜ (mulInvariantVectorField a xₜ)) t := by
        have hd := (hder t htI).const_add c₀
        have hχ : χ (c₀ + y a t) = 1 := χ.one_of_mem_closedBall (hin t htI)
        have hv : fhat (y a t, a) = coordinateField B (z t, a) := by
          simp only [fhat, hχ, one_smul, z]
        rw [hv] at hd
        exact hd
      have hft1 : xₜ ∈ φ.source := φ.map_target hzt
      have hft2 := mem_extChartAt_source (I := I₉) xₜ
      apply HasMFDerivAt.hasMFDerivWithinAt
      refine ⟨(continuousAt_extChartAt_symm'' hzt).comp h.continuousAt,
        HasDerivWithinAt.hasFDerivWithinAt ?_⟩
      simp only [mfld_simps, hasDerivWithinAt_univ]
      change HasDerivAt ((extChartAt I₉ xₜ ∘ φ.symm) ∘ z) (mulInvariantVectorField a xₜ) t
      rw [← tangentCoordChange_self (I := I₉) (x := xₜ) (z := xₜ)
          (v := mulInvariantVectorField a xₜ) hft2,
        ← tangentCoordChange_comp (x := (1 : B.group.Carrier)) ⟨⟨hft2, hft1⟩, hft2⟩]
      apply HasFDerivAt.comp_hasDerivAt _ _ h
      apply HasFDerivWithinAt.hasFDerivAt (s := Set.range I₉) _ <|
        mem_nhds_iff.mpr ⟨φ.target, extChartAt_target_subset_range _, hopen, hzt⟩
      rw [← φ.right_inv hzt]
      exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩
    have hexp : IsMIntegralCurveOn (fun t : ℝ => lieExponential B (t • a))
        (mulInvariantVectorField a) (Set.Ioo (-2) 2) := by
      rw [lieExponential_curve B a]
      exact ((invariantField_integralCurve B a).choose_spec.2).isMIntegralCurveOn _
    have h0 : (fun t : ℝ => lieExponential B (t • a)) 0 = (fun t => φ.symm (z t)) 0 := by
      simp only [zero_smul, lieExponential_zero, z, hy0, add_zero, c₀]
      exact (φ.left_inv (mem_extChartAt_source 1)).symm
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-2) 2)
      (invariantField_contMDiff B a) hexp hcurve h0
    have h1 := heq (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Ioo (-2) 2)
    simp only [one_smul] at h1
    exact ⟨h1, htarget 1 ⟨by norm_num, by norm_num⟩⟩
  filter_upwards [hgood.eventually_nhds, hsmooth m] with a ha hcd
  have hEq : lieExponential B =ᶠ[𝓝 a] fun b => φ.symm (c₀ + y b 1) := ha.mono fun _ hb => hb.1
  have hmem : c₀ + y a 1 ∈ φ.target := ha.self_of_nhds.2
  have hsymm : ContMDiffAt 𝓘(ℝ, B.group.Model) I₉ m φ.symm (c₀ + y a 1) :=
    contMDiffAt_infty.1 ((contMDiffOn_extChartAt_symm 1).contMDiffAt (hopen.mem_nhds hmem)) m
  exact (hsymm.comp a (contDiffAt_const.add hcd).contMDiffAt).congr_of_eventuallyEq hEq

private lemma lieExponential_smooth_of_near_zero (m : ℕ)
    {U : Set (LieAlgebra B)} (hU : IsOpen U) (hZero : 0 ∈ U)
    (hExp : ContMDiffOn 𝓘(ℝ, LieAlgebra B) I₉ m (lieExponential B) U) :
    ContMDiff 𝓘(ℝ, LieAlgebra B) I₉ m (lieExponential B) := by
  have : LieGroup I₉ (m : ℕ∞ω) B.group.Carrier :=
    LieGroup.of_le (n := ∞) (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  have hPow (A : LieAlgebra B) (n : ℕ) : lieExponential B ((n : ℝ) • A) =
      lieExponential B A ^ n := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_smul, lieExponential_zero, pow_zero]
    | succ n ih => rw [Nat.cast_succ, lieExponential_add, one_smul, ih, pow_succ]
  intro A
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hZero)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (‖A‖ / r))
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le ((le_max_left _ _).trans hn.le)
  have hSmall : (n : ℝ)⁻¹ • A ∈ U := by
    apply hBall
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnPos), inv_mul_eq_div, div_lt_iff₀ hnPos]
    have h := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hn)
    simpa only [mul_comm] using h
  have hScale : ContMDiffAt 𝓘(ℝ, LieAlgebra B) 𝓘(ℝ, LieAlgebra B) m
      (fun C : LieAlgebra B => (n : ℝ)⁻¹ • C) A := by
    have hConst : ContMDiffAt 𝓘(ℝ, LieAlgebra B) 𝓘(ℝ) m
        (fun _ : LieAlgebra B => (n : ℝ)⁻¹) A := contMDiffAt_const
    exact hConst.smul contMDiffAt_id
  have hScaled : ContMDiffAt 𝓘(ℝ, LieAlgebra B) I₉ m
      (fun C : LieAlgebra B => lieExponential B ((n : ℝ)⁻¹ • C)) A :=
    (hExp.contMDiffAt (hU.mem_nhds hSmall)).comp A hScale
  have hs (k : ℕ) : ContMDiffAt 𝓘(ℝ, LieAlgebra B) I₉ m
      (fun C : LieAlgebra B => lieExponential B ((n : ℝ)⁻¹ • C) ^ k) A := by
    induction k with
    | zero => simpa only [pow_zero] using
        (contMDiffAt_const (c := (1 : B.group.Carrier)) :
          ContMDiffAt 𝓘(ℝ, LieAlgebra B) I₉ m (fun _ => (1 : B.group.Carrier)) A)
    | succ k ih =>
      let f (C : LieAlgebra B) := lieExponential B ((n : ℝ)⁻¹ • C)
      have he : (fun C => f C ^ (k + 1)) = (fun C => f C ^ k) * f :=
        funext fun C => pow_succ (f C) k
      change ContMDiffAt 𝓘(ℝ, LieAlgebra B) I₉ m (fun C => f C ^ (k + 1)) A
      rw [he]
      exact ih.mul hScaled
  have he : (fun C : LieAlgebra B => lieExponential B ((n : ℝ)⁻¹ • C) ^ n) =
      lieExponential B := by
    funext C
    rw [← hPow, smul_smul, mul_inv_cancel₀ hnPos.ne', one_smul]
  exact he ▸ hs n

end Helpers

/-- **Connection forms, horizontal distributions and the affine space of principal connections.**
The infinitesimal right action identifies the Lie algebra `T₁G` with the vertical tangent bundle and
is the derivative of `p exp(t A)`. Smooth connection forms reproduce these generators and transform
by `Ad(g⁻¹)`; their kernels are exactly the smooth, invariant horizontal complements. A local
section pulls a connection back to its gauge potential. Connections form a nonempty real affine
space under tensorial one-forms, linearly identified with `Ω¹(M; ad P)`, where `ad P` has fibers
`AdjointFiber`. These base forms are encoded by their smooth equivariant representatives
`IsAdjointForm` on the pullback of the base tangent bundle. Each fundamental vector field is smooth,
and `Ad` is a linear action of the group on the Lie algebra.

Manifolds here are Hausdorff, second countable and without boundary. The norm on the fixed
Lie algebra is an auxiliary model norm.

Source: M. J. D. Hamilton, *Mathematical Gauge Theory*, Springer, 2017,
doi:10.1007/978-3-319-68439-0, Chapter 4, §4.2 and Chapter 5, §§5.1–5.2, Theorem 5.2.2.

Source: S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, 1963, Chapter
II, §1, Proposition 1.1.

Source: D. Bleecker, *Gauge Theory and Variational Principles*, 1981 (Dover reprint 2005), Chapters
1–2. -/
public theorem principal_ehresmann_connections (B : PrincipalBundle) :
  (∃ exp : LieAlgebra B → B.group.Carrier,
    ContMDiff 𝓘(ℝ, LieAlgebra B) 𝓘(ℝ, B.group.Model) ∞ exp ∧ exp 0 = 1 ∧
    (∀ (A : LieAlgebra B) (s t : ℝ), exp ((s + t) • A) = exp (s • A) * exp (t • A)) ∧
    (∀ A, mfderiv 𝓘(ℝ) 𝓘(ℝ, B.group.Model) (fun t : ℝ => exp (t • A)) 0 unitTangent = A) ∧
    ∀ p A, mfderiv 𝓘(ℝ) 𝓘(ℝ, B.total.Model)
      (fun t : ℝ => B.rightAction p (exp (t • A))) 0 unitTangent = fundamental B p A) ∧
  (∀ p, ∃ e : LieAlgebra B ≃L[ℝ] vertical B p,
    ∀ A, (e A).val = fundamental B p A) ∧
  (∀ A, ContMDiff 𝓘(ℝ, B.total.Model) (𝓘(ℝ, B.total.Model).tangent) ∞
    (fun p : B.total.Carrier =>
      (⟨p, fundamental B p A⟩ : TangentBundle 𝓘(ℝ, B.total.Model) B.total.Carrier))) ∧
  (∀ g, ∃ e : LieAlgebra B ≃L[ℝ] LieAlgebra B, ∀ A, e A = adjoint B g A) ∧
  (∀ A, adjoint B 1 A = A) ∧
  (∀ g h A, adjoint B (g * h) A = adjoint B g (adjoint B h A)) ∧
  (∀ form : OneForm B, IsConnection B form → IsHorizontal B (fun p => (form p).ker)) ∧
  (∀ H : ∀ p : B.total.Carrier, Submodule ℝ (TangentSpace 𝓘(ℝ, B.total.Model) p),
    IsHorizontal B H ↔ ∃! form : OneForm B, IsConnection B form ∧ ∀ p, (form p).ker = H p) ∧
  (∀ (form : OneForm B), IsConnection B form →
    ∀ (U : TopologicalSpace.Opens B.base.Carrier)
      (s : ContMDiffMap 𝓘(ℝ, B.base.Model) 𝓘(ℝ, B.total.Model) U B.total.Carrier ∞),
      (∀ x : U, B.projection (s x) = x.val) →
      ∃ A : LocalOneForm B U, ∀ x v,
        A x v = form (s x) (mfderiv 𝓘(ℝ, B.base.Model) 𝓘(ℝ, B.total.Model) s x v)) ∧
  (∃ form : OneForm B, IsConnection B form) ∧
  ∃ V : Submodule ℝ (OneForm B),
    (∀ form : OneForm B, form ∈ V ↔ IsTensorial B form) ∧
    (∃ affine : AddTorsor V {form : OneForm B // IsConnection B form},
      ∀ (a : V) (form : {form : OneForm B // IsConnection B form}),
        (affine.vadd a form).val = a.val + form.val) ∧
    ∃ W : Submodule ℝ (AdjointFormLift B),
      (∀ form : AdjointFormLift B, form ∈ W ↔ IsAdjointForm B form) ∧
      (∀ form : W, ∃! descended : ∀ x : B.base.Carrier,
          TangentSpace 𝓘(ℝ, B.base.Model) x → AdjointFiber B x,
        ∀ p v, descended (B.projection p) v =
          (Quot.mk _ (⟨p, rfl⟩, form.val p v) : AdjointFiber B (B.projection p))) ∧
      ∃ pullback : W ≃ₗ[ℝ] V, ∀ (form : W) p v,
        (pullback form).val p v = form.val p
          (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.base.Model) B.projection p v)
    := by
  have hex := exists_connection B
  obtain ⟨reference, hReference⟩ := hex
  refine ⟨?exponential, vertical_equiv B, fundamental_smooth B,
    fun g => ⟨adjointEquiv B g, fun _ => rfl⟩, adjoint_one B, adjoint_mul B,
    connection_horizontal B, horizontal_connection B reference hReference,
    (fun form _ U s _ => local_gauge_form B form U s), ⟨reference, hReference⟩,
    tensorialForms B, fun _ => Iff.rfl,
    ⟨connectionTorsor B ⟨reference, hReference⟩, fun _ _ => rfl⟩, adjointForms B, fun _ => Iff.rfl,
    fun form => descend_adjointForm B form.val form.property,
    LinearEquiv.ofBijective (pullbackLinear B)
      ⟨pullback_injective B, pullback_surjective B reference hReference⟩,
    fun _ _ _ => rfl⟩
  case exponential =>
    have he : ContMDiff 𝓘(ℝ, LieAlgebra B) 𝓘(ℝ, B.group.Model) ∞ (lieExponential B) :=
      contMDiff_infty.2 fun m => by
        obtain ⟨U, hU, hUopen, h0⟩ := eventually_nhds_iff.mp (lieExponential_eventually_smooth B m)
        exact lieExponential_smooth_of_near_zero B m hUopen h0
          (fun a ha => (hU a ha).contMDiffWithinAt)
    exact ⟨lieExponential B, he, lieExponential_zero B, lieExponential_add B,
      lieExponential_derivative B,
      orbit_exp_derivative B (lieExponential B) he (lieExponential_zero B)
        (lieExponential_derivative B)⟩

end WantedExt.Physics.PrincipalEhresmann
