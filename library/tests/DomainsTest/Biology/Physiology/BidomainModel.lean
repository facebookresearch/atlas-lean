/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.BidomainModel
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.Filter.AtTopBot.Group

/-!
# Tests for the bidomain model of cardiac tissue

* The standing assumptions of `bidomain_model` are satisfiable: the open unit ball of `ℝ³`, the
  identity conductivity tensors with the potentials `ξ ↦ ‖ξ‖² / 2`, and the cubic ionic current
  `h(t, x, r) = r³` satisfy every hypothesis, with `T = cm = CM = Ch = K2 = Ch' = 1`, `K1 = 0`
  and `f₂ = f₃ = 0` (`unitBallModel`).
* The construction is the solution predicate `IsBidomainSolution` (`unitBallModel_iff`).
* For these data, with zero applied current and zero initial data, the zero potentials solve the
  model (`unitBallModel_zero`), while potentials that break `v = ui - ue`, a boundary value or the
  initial value do not (`not_isBidomainSolution_of_ne_sub`, `not_isBidomainSolution_of_boundary`,
  `not_isBidomainSolution_of_initial`, `not_unitBallModel_one`).
-/

namespace DomainsTest.Biology.Physiology.BidomainModel

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff RealInnerProductSpace
open WantedExt.Biology.BidomainModelWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH10On)

/-! ### Clauses of the solution predicate -/

/-- A triple that breaks `v = ui - ue` at a point of the cylinder is no solution. -/
theorem not_isBidomainSolution_of_ne_sub {Ω : Set Space} {T cm : ℝ}
    {M : Fin 2 → SpaceTime → Tensor} {h : SpaceTime → ℝ → ℝ} {Iapp : Field} {v₀ : Space → ℝ}
    {ui ue v : Field} {z : SpaceTime} (hz : z ∈ cylinder Ω T) (hne : v z ≠ ui z - ue z) :
    ¬ IsBidomainSolution Ω T cm M h Iapp v₀ ui ue v :=
  fun hs => hne (hs.1 z hz)

/-- A triple whose intracellular potential is nonzero at a boundary point is no solution. -/
theorem not_isBidomainSolution_of_boundary {Ω : Set Space} {T cm : ℝ}
    {M : Fin 2 → SpaceTime → Tensor} {h : SpaceTime → ℝ → ℝ} {Iapp : Field} {v₀ : Space → ℝ}
    {ui ue v : Field} {t : ℝ} {x : Space} (ht : t ∈ Ioo 0 T) (hx : x ∈ frontier Ω)
    (hne : ui (t, x) ≠ 0) : ¬ IsBidomainSolution Ω T cm M h Iapp v₀ ui ue v :=
  fun hs => hne (hs.2.1 t ht x hx).1

/-- A triple whose transmembrane potential misses the initial value is no solution. -/
theorem not_isBidomainSolution_of_initial {Ω : Set Space} {T cm : ℝ}
    {M : Fin 2 → SpaceTime → Tensor} {h : SpaceTime → ℝ → ℝ} {Iapp : Field} {v₀ : Space → ℝ}
    {ui ue v : Field} {x : Space} (hx : x ∈ Ω) (hne : v (0, x) ≠ v₀ x) :
    ¬ IsBidomainSolution Ω T cm M h Iapp v₀ ui ue v :=
  fun hs => hne (hs.2.2.1 x hx)

/-! ### Data satisfying the standing assumptions -/

/-- Both conductivity tensors are the identity. -/
noncomputable def idM : Fin 2 → SpaceTime → Tensor := fun _ _ => 1

/-- The potentials `ξ ↦ ‖ξ‖² / 2`, whose partial derivatives are the coordinates of `ξ`. -/
noncomputable def halfSq : Fin 2 → SpaceTime → Space → ℝ := fun _ _ ξ => ‖ξ‖ ^ 2 / 2

/-- The cubic ionic current `h(t, x, r) = r³`. -/
noncomputable def cubic : SpaceTime → ℝ → ℝ := fun _ r => r ^ 3

theorem tensorApply_one (ξ : Space) : tensorApply 1 ξ = ξ := by
  ext l
  simp [tensorApply, Matrix.one_apply]

theorem tensorApply_zero (A : Tensor) : tensorApply A 0 = 0 := by
  ext l
  simp [tensorApply]

theorem unitBall_boundary :
    ∀ p ∈ frontier (ball (0 : Space) 1), ∃ ρ : Space → ℝ,
      EuclideanGeometry.IsLocalDefiningFunction (frontier (ball (0 : Space) 1)) ρ p ∧
        ∀ᶠ x in 𝓝 p, x ∈ ball (0 : Space) 1 ↔ ρ x < 0 := by
  intro p hp
  rw [frontier_ball (0 : Space) one_ne_zero, mem_sphere_zero_iff_norm] at hp
  have hderiv : HasFDerivAt (fun x : Space => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ p) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1
  refine ⟨fun x => ‖x‖ ^ 2 - 1, ⟨by simp [hp], ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt,
    ?_, ?_⟩, ?_⟩
  · rw [hderiv.fderiv]
    intro h0
    have h1 := congrArg (fun L : Space →L[ℝ] ℝ => L p) h0
    simp [innerSL_apply_apply, hp] at h1
  · refine Eventually.of_forall fun x => ?_
    rw [frontier_ball (0 : Space) one_ne_zero, mem_sphere_zero_iff_norm]
    constructor
    · intro hx
      simp [hx]
    · intro hx
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).1 (by linarith)
  · refine Eventually.of_forall fun x => ?_
    rw [mem_ball_zero_iff, sub_neg, sq_lt_one_iff₀ (norm_nonneg x)]

theorem idM_memLp : ∀ j l k, MemLp (fun z => idM j z l k) ⊤
    (volume.restrict (cylinder (ball (0 : Space) 1) 1)) :=
  fun _ l k => memLp_top_const ((1 : Tensor) l k)

theorem idM_coercive : ∀ j, ∀ᵐ z ∂volume.restrict (cylinder (ball (0 : Space) 1) 1),
    ∀ ξ : Space, 1 * ‖ξ‖ ^ 2 ≤ inner ℝ (tensorApply (idM j z) ξ) ξ :=
  fun _ => ae_of_all _ fun _ ξ => by
    simp [idM, tensorApply_one]

theorem halfSq_caratheodory :
    ∀ j, IsCaratheodoryOn (cylinder (ball (0 : Space) 1) 1) (halfSq j) := by
  intro j
  refine ⟨fun a => ?_, ae_of_all _ fun z => ?_⟩
  · show AEStronglyMeasurable (fun _ => ‖a‖ ^ 2 / 2) _
    exact aestronglyMeasurable_const
  · show Continuous fun ξ : Space => ‖ξ‖ ^ 2 / 2
    fun_prop

theorem halfSq_derivatives : ∀ j, ∀ᵐ z ∂volume.restrict (cylinder (ball (0 : Space) 1) 1),
    ∀ ξ : Space,
      (∀ l : Fin 3, HasDerivAt
        (fun s : ℝ => halfSq j z (ξ + s • EuclideanSpace.single l (1 : ℝ)))
        (tensorApply (idM j z) ξ l) 0) ∧
      ∃ a : ℝ, HasDerivAt (fun t => halfSq j (t, z.2) ξ) a z.1 ∧
        |a| ≤ 0 * halfSq j z ξ + (0 : Field) z := by
  intro j
  refine ae_of_all _ fun z ξ => ⟨fun l => ?_, 0, ?_, by simp⟩
  · have h1 : HasDerivAt (fun s : ℝ => ξ + s • EuclideanSpace.single l (1 : ℝ))
        (EuclideanSpace.single l (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single l (1 : ℝ))).const_add ξ
    have h2 := h1.norm_sq.div_const 2
    show HasDerivAt (fun s : ℝ => ‖ξ + s • EuclideanSpace.single l (1 : ℝ)‖ ^ 2 / 2)
      (tensorApply 1 ξ l) 0
    rw [tensorApply_one]
    convert h2 using 1
    simp [EuclideanSpace.inner_single_right]
  · show HasDerivAt (fun _ : ℝ => ‖ξ‖ ^ 2 / 2) 0 z.1
    exact hasDerivAt_const _ _

theorem cubic_caratheodory : IsCaratheodoryOn (cylinder (ball (0 : Space) 1) 1) cubic := by
  refine ⟨fun r => ?_, ae_of_all _ fun z => ?_⟩
  · show AEStronglyMeasurable (fun _ => r ^ 3) _
    exact aestronglyMeasurable_const
  · show Continuous fun r : ℝ => r ^ 3
    fun_prop

theorem cubic_zero : ∀ᵐ z ∂volume.restrict (cylinder (ball (0 : Space) 1) 1), cubic z 0 = 0 :=
  ae_of_all _ fun _ => by simp [cubic]

theorem cubic_secant : ∀ᵐ z ∂volume.restrict (cylinder (ball (0 : Space) 1) 1),
    ∀ r s : ℝ, r ≠ s → -1 ≤ (cubic z r - cubic z s) / (r - s) := by
  refine ae_of_all _ fun z r s hrs => ?_
  have hquot : (cubic z r - cubic z s) / (r - s) = r ^ 2 + r * s + s ^ 2 := by
    rw [div_eq_iff (sub_ne_zero.mpr hrs)]
    simp only [cubic]
    ring
  rw [hquot]
  nlinarith [sq_nonneg (r + s), sq_nonneg r, sq_nonneg s]

theorem ionicPrimitive_cubic (z : SpaceTime) (r : ℝ) : ionicPrimitive cubic z r = r ^ 4 / 4 := by
  simp only [ionicPrimitive, cubic, integral_pow]
  norm_num

theorem cubic_primitive : ∀ᵐ z ∂volume.restrict (cylinder (ball (0 : Space) 1) 1), ∀ r : ℝ,
    ∃ a : ℝ, HasDerivAt (fun t => ionicPrimitive cubic (t, z.2) r) a z.1 ∧
      |a| ≤ 1 * ionicPrimitive cubic z r + (0 : Field) z := by
  refine ae_of_all _ fun z r => ⟨0, ?_, ?_⟩
  · simp only [ionicPrimitive_cubic]
    exact hasDerivAt_const _ _
  · rw [ionicPrimitive_cubic]
    simp only [abs_zero, one_mul, Pi.zero_apply, add_zero]
    positivity

theorem cubic_ratio_eventually (z : SpaceTime) :
    (fun r : ℝ => ((cubic z r / r ^ 3 : ℝ) : EReal)) =ᶠ[comap (fun r : ℝ => |r|) atTop]
      fun _ => ((1 : ℝ) : EReal) := by
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with r hr
  have hr' : (1 : ℝ) ≤ |r| := hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    norm_num at hr'
  simp [cubic, div_self (pow_ne_zero 3 hr0)]

instance : NeBot (comap (fun r : ℝ => |r|) atTop) :=
  atTop_neBot.mono tendsto_abs_atTop_atTop.le_comap

theorem cubicLiminf_cubic (z : SpaceTime) : cubicLiminf cubic z = 1 := by
  rw [cubicLiminf, liminf_congr (cubic_ratio_eventually z), liminf_const, EReal.coe_one]

theorem cubicLimsup_cubic (z : SpaceTime) : cubicLimsup cubic z = 1 := by
  rw [cubicLimsup, limsup_congr (cubic_ratio_eventually z), limsup_const, EReal.coe_one]

theorem cubic_growth : ∀ z ∈ cylinder (ball (0 : Space) 1) 1,
    0 < cubicLiminf cubic z ∧ cubicLiminf cubic z ≤ cubicLimsup cubic z ∧
      cubicLimsup cubic z ≤ ((1 : ℝ) : EReal) := by
  intro z _
  rw [cubicLiminf_cubic, cubicLimsup_cubic, EReal.coe_one]
  exact ⟨zero_lt_one, le_rfl, le_rfl⟩

/-- `bidomain_model` at the unit ball, identity conductivities and the cubic ionic current, with
zero applied current and zero initial data: every standing assumption holds for these data. -/
noncomputable def unitBallModel : {model : Field → Field → Field → Prop // ∀ ui ue v,
    model ui ue v ↔ IsBidomainSolution (ball (0 : Space) 1) 1 1 idM cubic 0 0 ui ue v} :=
  bidomain_model (ball 0 1) 1 1 1 0 1 1 1 idM halfSq cubic 0 0 0 0
    isOpen_ball isBounded_ball unitBall_boundary one_pos one_pos one_pos one_pos one_pos one_pos
    idM_memLp idM_coercive halfSq_caratheodory integrableOn_zero halfSq_derivatives
    cubic_caratheodory cubic_zero cubic_secant integrableOn_zero cubic_primitive cubic_growth

/-- The construction is the solution predicate. -/
theorem unitBallModel_iff (ui ue v : Field) :
    unitBallModel.1 ui ue v ↔ IsBidomainSolution (ball (0 : Space) 1) 1 1 idM cubic 0 0 ui ue v :=
  Iff.rfl

/-! ### The zero solution -/

theorem isWeakPartialDerivOn_zero (Ω : Set Space) (i : Fin 3) :
    IsWeakPartialDerivOn Ω i (fun _ => 0) (fun _ => 0) := by
  intro φ _
  simp

theorem memH10On_zero (Ω : Set Space) : MemH10On Ω (fun _ => 0) := by
  refine ⟨MemLp.zero', fun _ _ => 0, fun i => ⟨MemLp.zero', isWeakPartialDerivOn_zero Ω i⟩,
    fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, fun i => ?_⟩
  · simp
  · have h : partialDeriv i (fun _ : E 3 => (0 : ℝ)) = fun _ => 0 :=
      funext fun x => by simp [partialDeriv]
    simp [h]

/-- The zero potentials solve the model with zero applied current and zero initial data. -/
theorem zero_isBidomainSolution :
    IsBidomainSolution (ball (0 : Space) 1) 1 1 idM cubic 0 0 0 0 0 := by
  unfold IsBidomainSolution
  refine ⟨fun _ _ => by simp, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, MemLp.zero, MemLp.zero,
    ⟨0, 0, MemLp.zero, MemLp.zero, fun ψ φ _ _ _ _ => by simp⟩, fun _ _ => 0,
    fun _ => MemLp.zero', ae_of_all _ fun t => ⟨memH10On_zero _, memH10On_zero _,
      fun l => ⟨isWeakPartialDerivOn_zero _ l, isWeakPartialDerivOn_zero _ l⟩⟩,
    fun ψ φ _ _ _ _ => ⟨by simp, fun j => by simp [tensorApply_zero], by simp [cubic], by simp,
      by simp, by simp [weakResidual, tensorApply_zero, cubic],
      by simp [weakResidual, tensorApply_zero, cubic]⟩⟩

theorem unitBallModel_zero : unitBallModel.1 0 0 0 :=
  (unitBallModel_iff 0 0 0).2 zero_isBidomainSolution

/-- Constant intracellular potential `1`, extracellular potential `0` and transmembrane potential
`1` satisfy `v = ui - ue` but not the boundary condition, so they do not solve the model. -/
theorem not_unitBallModel_one : ¬ unitBallModel.1 1 0 1 := by
  rw [unitBallModel_iff]
  have hx : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ frontier (ball (0 : Space) 1) := by
    rw [frontier_ball (0 : Space) one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  exact not_isBidomainSolution_of_boundary (t := 1 / 2) (by norm_num) hx (by simp)

end DomainsTest.Biology.Physiology.BidomainModel
