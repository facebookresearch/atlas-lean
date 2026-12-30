/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapyMaximalRegularSolutionGlobal
import DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
import DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWeakSolutionBoundedHolder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests for the global maximal regularity of a non-local tumour model

`WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.maximal_regular_solution_global`
is applied to the double-well tumour model `model N` on the unit ball of
`DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWeakSolutionBoundedHolder`.

* In dimension 2 the exponent is `p = 9/2`, so `s = 14/9`, the initial-data family
  `b + c (1 - ‖x‖²)²`, `2 + d (1 - ‖x‖²)²` includes non-constant profiles (`c ≠ 0` or `d ≠ 0`),
  and the therapy switched off at time `1/2` includes discontinuous controls (`e ≠ 0`).
* In dimension 3 the exponent is any `p > 5` and the initial data are constant.
* Without controls the total mass of `φ + σ` of the solution is conserved, in the sense of
  distributions in time.
-/

set_option linter.privateModule false

open MeasureTheory Set Filter Topology Function
open scoped ENNReal
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
open WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted
  (maximal_regular_solution_global)
open DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWeakSolutionBoundedHolder
  (model isC2Domain_ball kernelMass_model standingHypotheses_model)
open DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy (B_hypotheses deriv_F)

namespace DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapyMaximalRegularSolutionGlobal

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)

private theorem ball_B {N : ℕ} :
    (model N).B1 ∧ (model N).B2 ∧ (model N).B34 ∧ (model N).B7 := by
  have h := B_hypotheses 0
  have hc (c : ℝ) : IsWeakGradientOn univ (fun _ : ℝ^N => c) fun _ => 0 :=
    isWeakGradientOn_of_hasFDerivAt (fun x => by simpa using hasFDerivAt_const c x)
      continuous_const _
  exact ⟨Or.inl ⟨fun _ => 0, fun _ _ => 0, hc _, fun v => by simpa using hc 0⟩, h.2.1, h.2.2.1,
    h.2.2.2.1⟩

private theorem ball_control {N : ℕ} (c : ℝ) :
    MemLp (uncurry fun (_ : ℝ) (_ : ℝ^N) => c) ⊤ (cylinder (model N).Ω (model N).T) :=
  memLp_top_const c

private theorem ball_finite (N : ℕ) :
    IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ^N) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private theorem weakGradient_const {N : ℕ} (U : Set (ℝ^N)) (c : ℝ) :
    IsWeakGradientOn U (fun _ => c) fun _ => 0 :=
  isWeakGradientOn_of_hasFDerivAt (fun x => by simpa using hasFDerivAt_const c x)
    continuous_const _

private theorem deriv_well (N : ℕ) (s : ℝ) : deriv (model N).F s = s ^ 3 - s :=
  congrFun deriv_F s

/-- The potential of a spatially constant phase field. -/
private theorem chemicalPotential_const {N : ℕ} (c : ℝ) (σ : (ℝ^N) → ℝ) (x : ℝ^N) :
    (model N).chemicalPotential (fun _ => c) σ x = c ^ 3 - c := by
  have h1 := deriv_well N c
  have h2 : (model N).convolve (fun _ => c) x = (model N).kernelMass x * c := by
    simp only [Model.convolve, Model.kernelMass, integral_mul_const]
  rw [Model.chemicalPotential, h1, h2]
  simp only [model]
  ring

/-- A therapy of strength `d` that is switched off at time `1/2`. -/
private noncomputable def switched (N : ℕ) (d : ℝ) : ℝ → (ℝ^N) → ℝ :=
  fun t _ => if t < 1 / 2 then d else 0

private theorem switched_memLp (N : ℕ) (d : ℝ) :
    MemLp (uncurry (switched N d)) ⊤ (cylinder (model N).Ω (model N).T) := by
  have h : Measurable (uncurry (switched N d)) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      measurable_const
  refine memLp_top_of_bound h.aestronglyMeasurable |d| (ae_of_all _ fun z => ?_)
  simp only [uncurry, switched, Real.norm_eq_abs]
  split_ifs <;> simp

/-! ### Initial data -/

/-- The profile `(1 - ‖x‖²)²`, whose gradient vanishes on the unit sphere. -/
private noncomputable def bump (N : ℕ) (x : ℝ^N) : ℝ := (1 - ‖x‖ ^ 2) ^ 2

/-- The gradient of `bump`. -/
private noncomputable def bumpGrad (N : ℕ) (x : ℝ^N) : ℝ^N := (-4 * (1 - ‖x‖ ^ 2)) • x

private theorem bump_hasFDerivAt {N : ℕ} (x : ℝ^N) :
    HasFDerivAt (bump N) (innerSL ℝ (bumpGrad N x)) x := by
  have h1 : HasFDerivAt (fun x : ℝ^N => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine ((h1.const_sub 1).pow 2).congr_fderiv ?_
  ext v
  simp [bumpGrad]
  ring

private theorem bumpGrad_contDiff (N : ℕ) : ContDiff ℝ 1 (bumpGrad N) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).smul contDiff_id

/-- The initial datum `b + c (1 - ‖x‖²)²` has gradient `c • bumpGrad`. -/
private theorem datum_hasFDerivAt {N : ℕ} (b c : ℝ) (x : ℝ^N) :
    HasFDerivAt (fun x => b + c * bump N x) (innerSL ℝ (c • bumpGrad N x)) x := by
  refine (((bump_hasFDerivAt x).const_mul c).const_add b).congr_fderiv ?_
  ext v
  simp

private theorem datum_continuous (N : ℕ) (b c : ℝ) : Continuous fun x => b + c * bump N x := by
  unfold bump
  fun_prop

/-- Continuous functions are in every `Lᵖ` of the ball. -/
private theorem memLp_ball {N : ℕ} {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {f : (ℝ^N) → F} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Metric.ball (0 : ℝ^N) 1)) := by
  have := ball_finite N
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ^N) 1).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem measurableSet_ball).mono
    fun x hx => hC x (Metric.ball_subset_closedBall hx))

/-- In dimension 2 a gradient of class `C¹` has a bounded Gagliardo integrand of order
`1 - 2 / p`, which is therefore integrable on the square of the unit ball. -/
private theorem gagliardo_integrable {p : ℝ} (hp : 4 < p) {G : (ℝ^2) → ℝ^2} (hG : ContDiff ℝ 1 G) :
    IntegrableOn (gagliardo 2 (2 - 2 / p) p G)
      (Metric.ball (0 : ℝ^2) 1 ×ˢ Metric.ball (0 : ℝ^2) 1) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨L, hL⟩ := hG.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ^2) 1) (isCompact_closedBall _ _)
  have hm : Measurable (gagliardo 2 (2 - 2 / p) p G) := by
    have := hG.continuous.measurable
    unfold gagliardo
    fun_prop
  refine Measure.integrableOn_of_bounded (M := (L : ℝ) ^ p) ?_ hm.aestronglyMeasurable ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
  · refine (ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)).mono fun z hz => ?_
    have h1 : ‖G z.1 - G z.2‖ ≤ L * ‖z.1 - z.2‖ := by
      simpa [dist_eq_norm] using hL.dist_le_mul _ (Metric.ball_subset_closedBall hz.1) _
        (Metric.ball_subset_closedBall hz.2)
    have h2 : ((2 : ℕ) : ℝ) + (2 - 2 / p - 1) * p = p := by
      field_simp
      norm_num
      ring
    rw [gagliardo, h2, Real.norm_of_nonneg (by positivity)]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    rw [← Real.mul_rpow (NNReal.coe_nonneg L) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le

/-- A continuous field that vanishes on the unit sphere has zero normal trace. -/
private theorem trace_zero {N : ℕ} {G : (ℝ^N) → ℝ^N} (hG : Continuous G)
    (h0 : ∀ x, ‖x‖ = 1 → G x = 0) :
    HasZeroNormalTrace (Metric.ball (0 : ℝ^N) 1) (fun x => ‖x‖ ^ 2 - 1) G := by
  refine ⟨G, hG.continuousOn, ae_of_all _ fun _ => rfl, fun x hx => ?_⟩
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
  rw [h0 x hx, map_zero]

/-- The potential of `model N` is `φ³ + φ` minus a constant. -/
private theorem chemicalPotential_ball {N : ℕ} (φ σ : (ℝ^N) → ℝ) (x : ℝ^N) :
    (model N).chemicalPotential φ σ x = φ x ^ 3 + φ x -
      2 / volume.real (Metric.ball (0 : ℝ^N) 1) * ∫ y in Metric.ball (0 : ℝ^N) 1, φ y := by
  have h2 : (model N).convolve φ x = 2 / volume.real (Metric.ball (0 : ℝ^N) 1) *
      ∫ y in Metric.ball (0 : ℝ^N) 1, φ y := integral_const_mul _ _
  rw [Model.chemicalPotential, kernelMass_model, deriv_well, h2]
  simp only [model]
  ring

/-- In dimension 2 the initial data `b + c (1 - ‖x‖²)²` and `2 + d (1 - ‖x‖²)²` are compatible for
every `p > 4`. -/
private theorem datum_compatible {p : ℝ} (hp : 4 < p) (b c d : ℝ) :
    (model 2).IsCompatibleWsp (fun x => ‖x‖ ^ 2 - 1) (2 - 2 / p) p
      (fun x => b + c * bump 2 x) (fun x => 2 + d * bump 2 x)
      (fun x => c • bumpGrad 2 x) fun x => d • bumpGrad 2 x := by
  have hc := (bumpGrad_contDiff 2).continuous
  have h0 (x : ℝ^2) (hx : ‖x‖ = 1) : bumpGrad 2 x = 0 := by simp [bumpGrad, hx]
  have hW (b c : ℝ) : IsWspWith (2 - 2 / p) p (Metric.ball (0 : ℝ^2) 1)
      (fun x => b + c * bump 2 x) fun x => c • bumpGrad 2 x :=
    ⟨⟨memLp_ball (datum_continuous 2 b c) _, isWeakGradientOn_of_hasFDerivAt
      (datum_hasFDerivAt b c) (hc.const_smul c) _, memLp_ball (hc.const_smul c) _⟩,
      gagliardo_integrable hp ((bumpGrad_contDiff 2).const_smul c)⟩
  refine ⟨hW b c, hW 2 d, ⟨fun x => (3 * (b + c * bump 2 x) ^ 2 + 1) • c • bumpGrad 2 x,
    ?_, trace_zero ?_ fun x hx => by simp [h0 x hx]⟩, ?_⟩
  · rw [funext (chemicalPotential_ball (N := 2) (fun x => b + c * bump 2 x) _)]
    refine isWeakGradientOn_of_hasFDerivAt (fun x => ?_) ?_ _
    · have h := datum_hasFDerivAt b c x
      refine (((h.pow 3).add h).sub_const _).congr_fderiv ?_
      ext v
      simp
      ring
    · exact (((datum_continuous 2 b c).pow 2).const_mul 3 |>.add continuous_const).smul
        (hc.const_smul c)
  · exact (((datum_continuous 2 b c).pow 2).const_mul 3 |>.add continuous_const).smul
      (hc.const_smul c)
  · have h1 : (fun x => d • bumpGrad 2 x) - (model 2).χ • (fun x => c • bumpGrad 2 x) =
        fun x => d • bumpGrad 2 x := by
      funext x
      simp [model]
    rw [h1]
    exact trace_zero (hc.const_smul d) fun x hx => by simp [h0 x hx]

/-- Constant initial data are compatible in every dimension and for every exponent `p > 0`. -/
private theorem const_compatible (N : ℕ) {p : ℝ} (hp : 0 < p) (b : ℝ) :
    (model N).IsCompatibleWsp (fun x => ‖x‖ ^ 2 - 1) (2 - 2 / p) p (fun _ => b) (fun _ => 2)
      (fun _ => 0) fun _ => 0 := by
  have := ball_finite N
  have hg : gagliardo N (2 - 2 / p) p (fun _ : ℝ^N => (0 : ℝ^N)) = fun _ => 0 := by
    funext z
    simp [gagliardo, Real.zero_rpow hp.ne']
  have h1 (c : ℝ) : IsWspWith (2 - 2 / p) p (Metric.ball (0 : ℝ^N) 1) (fun _ => c) fun _ => 0 :=
    ⟨⟨memLp_const c, weakGradient_const _ c, memLp_const 0⟩, by rw [hg]; exact integrableOn_zero⟩
  have h2 : HasZeroNormalTrace (Metric.ball (0 : ℝ^N) 1) (fun x => ‖x‖ ^ 2 - 1) fun _ => 0 :=
    trace_zero continuous_const fun _ _ => rfl
  have h3 : (model N).chemicalPotential (fun _ => b) (fun _ => 2) = fun _ => b ^ 3 - b :=
    funext fun x => chemicalPotential_const b _ x
  refine ⟨h1 b, h1 2, ⟨fun _ => 0, ?_, h2⟩, ?_⟩
  · rw [h3]
    exact weakGradient_const _ _
  · have h4 : (fun _ : ℝ^N => (0 : ℝ^N)) - (model N).χ • (fun _ : ℝ^N => (0 : ℝ^N)) =
        fun _ => 0 := by
      funext x
      simp
    rw [h4]
    exact h2

/-! ### The theorem for the ball model -/

/-- Dimension 2, exponent `9/2`: a maximal regular solution on `[0, 1)` exists for the switched
therapy of any strength `e` and the initial data `b + c (1 - ‖x‖²)²`, `2 + d (1 - ‖x‖²)²`. -/
example (b c d e : ℝ) : ∃ φ σ : SpaceTimeField 2,
    (model 2).IsMaxRegSolution (fun x => ‖x‖ ^ 2 - 1) (9 / 2) 1 (14 / 9) 1 (switched 2 e)
      (fun _ _ => 0) (fun x => b + c * bump 2 x) (fun x => 2 + d * bump 2 x) φ σ := by
  have h := datum_compatible (p := 9 / 2) (by norm_num) b c d
  rw [show (2 : ℝ) - 2 / (9 / 2) = 14 / 9 by norm_num] at h
  exact maximal_regular_solution_global (model 2) _ (.inl rfl) (isC2Domain_ball 2) one_pos
    (standingHypotheses_model 2) ball_B.1 ball_B.2.1 ball_B.2.2.1 ball_B.2.2.2 rfl (by norm_num)
    (by norm_num) (switched_memLp 2 e) (ball_control 0) h

/-- Dimension 3, any exponent `p > 5`: a maximal regular solution on `[0, 1)` exists for the
switched therapy of any strength `e` and constant initial data. -/
example {p : ℝ} (hp : 5 < p) (b e : ℝ) : ∃ φ σ : SpaceTimeField 3,
    (model 3).IsMaxRegSolution (fun x => ‖x‖ ^ 2 - 1) p 1 (2 - 2 / p) 1 (switched 3 e)
      (fun _ _ => 0) (fun _ => b) (fun _ => 2) φ σ :=
  maximal_regular_solution_global (model 3) _ (.inr rfl) (isC2Domain_ball 3) one_pos
    (standingHypotheses_model 3) ball_B.1 ball_B.2.1 ball_B.2.2.1 ball_B.2.2.2 rfl
    (by norm_num; exact hp) rfl (switched_memLp 3 e) (ball_control 0)
    (const_compatible 3 (by linarith) b)

/-- Without controls there is a maximal regular solution, for initial data including non-constant
profiles (`c ≠ 0` or `d ≠ 0`), whose total mass of `φ + σ` is conserved: its time derivative in
the sense of distributions on `(0, τ)` vanishes for every `τ < 1`. -/
example (b c d : ℝ) : ∃ φ σ : SpaceTimeField 2,
    (model 2).IsMaxRegSolution (fun x => ‖x‖ ^ 2 - 1) (9 / 2) 1 (2 - 2 / (9 / 2)) 1
      (fun _ _ => 0) (fun _ _ => 0) (fun x => b + c * bump 2 x) (fun x => 2 + d * bump 2 x) φ σ ∧
    φ.val 0 =ᵐ[volume.restrict (Metric.ball (0 : ℝ^2) 1)] (fun x => b + c * bump 2 x) ∧
    σ.val 0 =ᵐ[volume.restrict (Metric.ball (0 : ℝ^2) 1)] (fun x => 2 + d * bump 2 x) ∧
    ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ → ℝ, IsTimeTest τ θ →
      ∫ z, (φ.val z.1 z.2 + σ.val z.1 z.2) * deriv θ z.1
        ∂(cylinder (Metric.ball (0 : ℝ^2) 1) τ) = 0 := by
  obtain ⟨φ, σ, hsol⟩ := maximal_regular_solution_global (model 2) _
    (.inl rfl) (isC2Domain_ball 2) one_pos (standingHypotheses_model 2) ball_B.1 ball_B.2.1
    ball_B.2.2.1 ball_B.2.2.2 rfl (p := 9 / 2) (by norm_num) rfl (ball_control 0) (ball_control 0)
    (datum_compatible (by norm_num) b c d)
  have hsol0 := hsol
  obtain ⟨⟨Dμ, h⟩, -, -, h1, h2⟩ := hsol
  refine ⟨φ, σ, hsol0, h1, h2, fun τ hτ θ hθ => ?_⟩
  let ζ : ContDiffBump (0 : ℝ^2) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨i1, e1, i2, e2⟩ := (h τ hτ).2.2.2.2.1 θ hθ ζ ⟨ζ.contDiff, ζ.hasCompactSupport⟩
  have h3 := (integral_add i1 i2).trans (by rw [e1, e2, add_zero])
  rw [← neg_eq_zero, ← integral_neg, ← h3]
  refine integral_congr_ae ?_
  have h4 : ∀ᵐ z ∂(cylinder (Metric.ball (0 : ℝ^2) 1) τ), z.2 ∈ Metric.ball (0 : ℝ^2) 1 := by
    rw [cylinder, Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun z hz => hz.2
  filter_upwards [h4] with z hz
  have h5 : ζ z.2 = 1 := ζ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have h6 : fderiv ℝ ζ z.2 = 0 := by
    have : (ζ : (ℝ^2) → ℝ) =ᶠ[𝓝 z.2] fun _ => 1 :=
      (Metric.isOpen_ball.mem_nhds hz |> Filter.eventually_of_mem) fun x hx =>
        ζ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    rw [this.fderiv_eq, fderiv_const_apply]
  simp only [h5, h6, _root_.zero_apply]
  ring

end DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapyMaximalRegularSolutionGlobal
