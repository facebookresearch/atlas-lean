/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.BoundaryDrugInjectionWeakSolutionUnique
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import all DomainsTest.Biology.CancerGenomics.BoundaryDrugInjectionTumourDecay
public import DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

/-! # Uniqueness of weak solutions on the unit interval

The uniqueness theorem `weakSolution_unique` on two solutions that are not zero.

* A steady state with a nonzero injection: for `modelFlux` and the constant rate `rate`, whose flux
  through the boundary is `2`, the state `stateFlux` with `N = 1`, `T = I = 0` and `U = 2 + x²` is a
  weak solution (`isWeakSolution_stateFlux`). Every weak solution on `(0, 1)` has the same four densities almost everywhere as `stateFlux`
  (`flux_unique`), so no state with `U < 2` is one (`not_isWeakSolution_of_drug_lt`).
* A time-dependent solution without injection: `stateDecay`, with `N = U = 0`, `T = e^{-t} / 8` and
  `I = 2 - e^{-t} / 8`, has the same four densities almost everywhere as every weak solution of `modelDecay` on `(0, 1)`
  for the zero rate (`decay_unique`), so the state with constant tumour density `1 / 8` is not a weak solution
  (`not_isWeakSolution_constantTumour`).
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (surfaceMeasure cylMeasure lateralMeasure IsH1 IsTrace)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (integral_partialDeriv_eq_zero)
open DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

namespace DomainsTest.Biology.CancerGenomics.BoundaryDrugInjectionWeakSolutionUnique

local notation "Ω₁" => Metric.ball (0 : E 1) 1

/-! ### A steady state with injection through the boundary -/

@[expose] public section

/-- The drug concentration `2 + x²` of the steady state. -/
noncomputable def drug (x : E 1) : ℝ := 2 + x 0 ^ 2

/-- The rate `2 / H(1/2)`, whose flux at the normal-cell density `1` is `2`. -/
noncomputable def rate : ℝ := 2 / Real.smoothTransition (1 / 2)

/-- `model₀` with the carrying capacity `1 / b₁ = 2`, the growth coefficient
`r₁ = 2 (1 - e^{-(2 + x²)})`, the consumption rate `k₂ = 2 / (2 + x²)` and the initial data
`(1, 0, 0, 2 + x²)`. -/
noncomputable def modelFlux : Model 1 :=
  { model₀ with
    rates := { rates₁ with b₁ := 1 / 2 }
    r := fun i _ x _ => if i = 0 then 2 * (1 - Real.exp (-drug x)) else 1
    k₂ := fun _ x _ => 2 / drug x
    init := ![fun _ => 1, fun _ => 0, fun _ => 0, drug] }

/-- The steady state `N = 1`, `T = I = 0`, `U = 2 + x²`, with `∂U = 2 x` and `NΓ = 1`. -/
noncomputable def stateFlux : State 1 :=
  { state₀ 1 with N := fun _ _ => 1, NΓ := fun _ _ => 1, U := fun _ x => drug x,
                  DU := fun _ _ x => 2 * x 0 }

end

theorem two_le_drug (x : E 1) : 2 ≤ drug x := by
  unfold drug
  linarith [sq_nonneg (x 0)]

theorem abs_coord_lt {x : E 1} (hx : x ∈ Ω₁) : |x 0| < 1 :=
  (PiLp.norm_apply_le x 0).trans_lt (mem_ball_zero_iff.mp hx)

theorem drug_le {x : E 1} (hx : x ∈ Ω₁) : drug x ≤ 3 := by
  have h := (sq_lt_one_iff_abs_lt_one _).mpr (abs_coord_lt hx)
  unfold drug
  linarith

theorem coord_contDiff : ContDiff ℝ ∞ fun x : E 1 => x 0 :=
  (EuclideanSpace.proj 0 : E 1 →L[ℝ] ℝ).contDiff

theorem drug_contDiff : ContDiff ℝ ∞ drug := contDiff_const.add (coord_contDiff.pow 2)

theorem partialDeriv_drug (i : Fin 1) (x : E 1) : partialDeriv i drug x = 2 * x 0 := by
  have h0 : HasFDerivAt (fun x : E 1 => x 0) (EuclideanSpace.proj 0 : E 1 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : E 1 →L[ℝ] ℝ).hasFDerivAt
  have h := (h0.pow 2).const_add 2
  rw [Subsingleton.elim i 0, partialDeriv, show drug = fun x => 2 + x 0 ^ 2 from rfl, h.fderiv]
  simp

theorem memLp_ball {f : E 1 → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x ∈ Ω₁, |f x| ≤ C) :
    MemLp f 2 (volume.restrict Ω₁) :=
  MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_ball).mono fun x hx => hC x hx)

theorem abs_drug_le {x : E 1} (hx : x ∈ Ω₁) : |drug x| ≤ 3 := by
  rw [abs_of_nonneg (zero_le_two.trans (two_le_drug x))]
  exact drug_le hx

theorem abs_two_mul_le {x : E 1} (hx : x ∈ Ω₁) : |2 * x 0| ≤ 2 := by
  rw [abs_mul, abs_two]
  linarith [abs_coord_lt hx]

theorem isWeakPartialDerivOn_drug (i : Fin 1) :
    IsWeakPartialDerivOn Ω₁ i drug fun x => 2 * x 0 := by
  intro φ hφ
  have hd (x : E 1) := (drug_contDiff.differentiable (by simp)).differentiableAt (x := x)
  have hp (x : E 1) := (hφ.1.differentiable (by simp)).differentiableAt (x := x)
  have hψ : IsTestFunctionOn Ω₁ fun x => drug x * φ x :=
    ⟨drug_contDiff.mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_right).trans hφ.2.2⟩
  have h := integral_partialDeriv_eq_zero hψ i
  have he : partialDeriv i (fun x => drug x * φ x) =
      fun x => drug x * partialDeriv i φ x + 2 * x 0 * φ x := by
    funext x
    rw [← partialDeriv_drug i x]
    simp only [partialDeriv, fderiv_fun_mul (hd x) (hp x), add_apply, smul_apply, smul_eq_mul]
    ring
  have hc : Continuous (partialDeriv i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => drug x * partialDeriv i φ x) :=
    (drug_contDiff.continuous.mul hc).integrable_of_hasCompactSupport
      ((hφ.2.1.fderiv_apply (𝕜 := ℝ) _).mul_left)
  have h2 : Integrable fun x => 2 * x 0 * φ x :=
    ((continuous_const.mul coord_contDiff.continuous).mul hφ.1.continuous
      ).integrable_of_hasCompactSupport hφ.2.1.mul_left
  rw [he, integral_add h1.restrict h2.restrict] at h
  linarith

/-- The unit surface measure of the interval counts its two end points. -/
theorem surfaceMeasure_ball : surfaceMeasure Ω₁ =
    Measure.dirac (EuclideanSpace.single 0 1) + Measure.dirac (-EuclideanSpace.single 0 1) := by
  have hne : (EuclideanSpace.single 0 1 : E 1) ≠ -EuclideanSpace.single 0 1 := fun h => by
    have := congrArg (fun x : E 1 => x 0) h
    norm_num at this
  have hfr : frontier Ω₁ = {EuclideanSpace.single 0 1} ∪ {-EuclideanSpace.single 0 1} := by
    refine Subset.antisymm frontier_ball_subset ?_
    rw [frontier_ball (0 : E 1) one_ne_zero]
    rintro x (rfl | rfl) <;> simp
  rw [surfaceMeasure, hfr, Measure.restrict_union (by simpa using hne) (measurableSet_singleton _),
    Measure.restrict_singleton, Measure.restrict_singleton]
  simp

theorem setIntegral_ball (f : E 1 → ℝ) :
    ∫ x in Ω₁, f x = ∫ y in Ioo (-1 : ℝ) 1, f (y • EuclideanSpace.single 0 1) := by
  let e : ℝ ≃ᵐ E 1 := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 _)
  have he : ∀ y, e y = y • EuclideanSpace.single 0 1 := fun y => by
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp [e]
  have hm : MeasurePreserving e volume volume :=
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _).trans (PiLp.volume_preserving_toLp (Fin 1))
  have hs : e ⁻¹' Ω₁ = Ioo (-1 : ℝ) 1 := by
    ext y
    rw [mem_preimage, he, mem_ball_zero_iff, norm_smul]
    simp [abs_lt]
  rw [← hm.setIntegral_preimage_emb e.measurableEmbedding f, hs]
  simp only [he]

/-- The Gauss–Green formula on the interval for the field `φ(x) x`. -/
theorem gaussGreen_smooth {φ : E 1 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x in Ω₁, (x 0 * partialDeriv 0 φ x + φ x) = ∫ x, φ x ∂surfaceMeasure Ω₁ := by
  let e : E 1 := EuclideanSpace.single 0 1
  have hc : Continuous (partialDeriv 0 φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hl : Continuous fun y : ℝ => y • e := continuous_id.smul continuous_const
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => y * φ (y • e))
      (y * partialDeriv 0 φ (y • e) + φ (y • e)) y := by
    have h1 : HasDerivAt (fun y : ℝ => y • e) e y := by
      simpa using (hasDerivAt_id y).smul_const e
    have h2 := ((hφ.differentiable (by simp)).differentiableAt (x := y • e)
      ).hasFDerivAt.comp_hasDerivAt y h1
    refine ((hasDerivAt_id' y).fun_mul h2).congr_deriv ?_
    change 1 * φ (y • e) + y * fderiv ℝ φ (y • e) e = y * fderiv ℝ φ (y • e) e + φ (y • e)
    ring
  have hi : ∫ y in Ioo (-1 : ℝ) 1, (y * partialDeriv 0 φ (y • e) + φ (y • e)) =
      1 * φ ((1 : ℝ) • e) - -1 * φ ((-1 : ℝ) • e) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (((continuous_id.mul (hc.comp hl)).add (hφ.continuous.comp hl)).intervalIntegrable _ _)
  have hx (y : ℝ) : (y • e) 0 = y := by simp [e]
  rw [setIntegral_ball, surfaceMeasure_ball, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp only [e, hx] at hi ⊢
  rw [hi]
  simp

theorem tendsto_integral_of_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {F : ℕ → α → ℝ} (hf : MemLp f 2 μ) (hF : ∀ k, MemLp (F k) 2 μ)
    (h : Tendsto (fun k => eLpNorm (F k - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, F k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_L1' f
    (Eventually.of_forall fun k => (hF k).integrable one_le_two) ?_
  have hb := ENNReal.Tendsto.mul_const (b := μ univ ^ (1 / (1 : ℝ≥0∞).toReal -
    1 / (2 : ℝ≥0∞).toReal)) h (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (measure_ne_top _ _)))
  rw [zero_mul] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
    fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      ((hF k).sub hf).aestronglyMeasurable

/-- The Gauss–Green formula on the interval for a function of `H¹` and its trace. -/
theorem gaussGreen {ζ : E 1 → ℝ} {Dζ : Fin 1 → E 1 → ℝ} {ζΓ : E 1 → ℝ} (h1 : IsH1 Ω₁ ζ Dζ)
    (h : IsTrace Ω₁ ζ Dζ ζΓ) :
    ∫ x in Ω₁, (x 0 * Dζ 0 x + ζ x) = ∫ x, ζΓ x ∂surfaceMeasure Ω₁ := by
  obtain ⟨hΓ, φ, hφ, h0, hD, hS⟩ := h
  have hc (k : ℕ) : Continuous (partialDeriv 0 (φ k)) :=
    ((hφ k).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hm {f : E 1 → ℝ} (hf : MemLp f 2 (volume.restrict Ω₁)) :
      MemLp (fun x => x 0 * f x) 2 (volume.restrict Ω₁) :=
    hf.of_le (coord_contDiff.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_ball).mono fun x hx => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_coord_lt hx).le)
  have hp (k : ℕ) : MemLp (partialDeriv 0 (φ k)) 2 (volume.restrict Ω₁) :=
    (hc k).memLp_of_hasCompactSupport ((hφ k).2.fderiv_apply (𝕜 := ℝ) _)
  have hq (k : ℕ) (μ : Measure (E 1)) [IsFiniteMeasure μ] : MemLp (φ k) 2 μ :=
    (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2
  have hl := (tendsto_integral_of_L2 (F := fun k x => x 0 * partialDeriv 0 (φ k) x)
    (hm (h1.2 0).1) (fun k => hm (hp k)) (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hD 0) (fun _ => zero_le) fun k => by
        refine eLpNorm_mono_ae ((((hm (hp k)).sub (hm (h1.2 0).1))).aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_ball).mono fun x hx => ?_)
        simp only [Pi.sub_apply, ← mul_sub, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_coord_lt hx).le)).add
    (tendsto_integral_of_L2 h1.1 (fun k => hq k _) h0)
  rw [← integral_add ((hm (h1.2 0).1).integrable one_le_two) (h1.1.integrable one_le_two)] at hl
  refine tendsto_nhds_unique hl ?_
  refine (tendsto_integral_of_L2 hΓ (fun k => hq k _) hS).congr fun k => ?_
  rw [← gaussGreen_smooth (hφ k).1, integral_add ((hm (hp k)).integrable one_le_two)
    ((hq k _).integrable one_le_two)]

/-- `2 + x²` solves the steady equation with source `-2` and boundary flux `2`. -/
theorem isWeakEquation_drug {F g : ℝ → E 1 → ℝ} (hF : ∀ t x, F t x = -2)
    (hg : ∀ t x, g t x = 2) : IsWeakEquation 1 Ω₁ (fun _ _ => 1) (fun _ x => drug x)
      (fun _ _ x => 2 * x 0) drug F g := by
  have hs : ∀ᵐ z ∂cylMeasure 1 Ω₁, z.2 ∈ Ω₁ :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun z hz => hz.2
  have hU : MemLp drug 2 (volume.restrict Ω₁) :=
    memLp_ball drug_contDiff.continuous fun x hx => abs_drug_le hx
  have hx : Continuous fun x : E 1 => 2 * x 0 := continuous_const.mul coord_contDiff.continuous
  refine ⟨⟨MemLp.of_bound (drug_contDiff.continuous.comp continuous_snd).aestronglyMeasurable 3
      (hs.mono fun z hz => abs_drug_le hz), fun _ => MemLp.of_bound
      (hx.comp continuous_snd).aestronglyMeasurable 2 (hs.mono fun z hz => abs_two_mul_le hz),
      ae_of_all _ fun t i => isWeakPartialDerivOn_drug i⟩, ⟨fun t _ => hU, fun s _ => ?_⟩,
    EventuallyEq.rfl, ?_⟩
  · simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds
  · intro θ hθ ζ Dζ ζΓ h1 htr
    have hθi : Integrable θ (volume.restrict (Ioo 0 1)) :=
      (hθ.1.continuous.integrable_of_hasCompactSupport hθ.2.1).restrict
    have hθ' : Integrable (fun t => -deriv θ t) (volume.restrict (Ioo 0 1)) :=
      ((hθ.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport hθ.2.1.deriv
        ).restrict.neg
    have hG : Integrable (fun x => 2 * (x 0 * Dζ 0 x + ζ x)) (volume.restrict Ω₁) := by
      have h2 := ((memLp_ball hx fun x hx => abs_two_mul_le hx).integrable_mul (h1.2 0).1).add
        ((h1.1.integrable one_le_two).const_mul 2)
      refine h2.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    have hUζ : Integrable (fun x => drug x * ζ x) (volume.restrict Ω₁) := hU.integrable_mul h1.1
    have hL : ∫ z, (-(deriv θ z.1 * drug z.2 * ζ z.2) +
        θ z.1 * (1 * ∑ i, 2 * z.2 0 * Dζ i z.2 - F z.1 z.2 * ζ z.2)) ∂cylMeasure 1 Ω₁ =
        (∫ t in Ioo (0 : ℝ) 1, θ t) * (2 * ∫ x, ζΓ x ∂surfaceMeasure Ω₁) := by
      have hfun : (fun z : ℝ × E 1 => -(deriv θ z.1 * drug z.2 * ζ z.2) +
          θ z.1 * (1 * ∑ i, 2 * z.2 0 * Dζ i z.2 - F z.1 z.2 * ζ z.2)) =
          fun z => -deriv θ z.1 * (drug z.2 * ζ z.2) +
            θ z.1 * (2 * (z.2 0 * Dζ 0 z.2 + ζ z.2)) := by
        funext z
        rw [hF, Fin.sum_univ_one]
        ring
      rw [hfun, cylMeasure_eq_prod, integral_add (hθ'.mul_prod hUζ)
        (hθi.mul_prod hG),
        integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := volume.restrict Ω₁)
          (fun t => -deriv θ t) (fun x => drug x * ζ x),
        integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := volume.restrict Ω₁)
          θ (fun x => 2 * (x 0 * Dζ 0 x + ζ x)), integral_neg, integral_deriv_timeTest hθ,
        integral_const_mul, gaussGreen h1 htr]
      ring
    have hR : ∫ z, θ z.1 * g z.1 z.2 * ζΓ z.2 ∂lateralMeasure 1 Ω₁ =
        (∫ t in Ioo (0 : ℝ) 1, θ t) * (2 * ∫ x, ζΓ x ∂surfaceMeasure Ω₁) := by
      have hfun : (fun z : ℝ × E 1 => θ z.1 * g z.1 z.2 * ζΓ z.2) =
          fun z => θ z.1 * (2 * ζΓ z.2) := by
        funext z
        rw [hg]
        ring
      rw [hfun, lateralMeasure, integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
        (ν := surfaceMeasure Ω₁) θ (fun x => 2 * ζΓ x), integral_const_mul]
    exact hL.trans hR.symm

theorem exp_neg_drug_le (x : E 1) : Real.exp (-drug x) ≤ 1 / 3 := by
  have h := two_le_drug x
  have h1 := Real.add_one_le_exp (drug x)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem modelFlux_hypotheses : modelFlux.Hypotheses 1 1 2 (1 / 2) := by
  have h := model₀_hypotheses
  have hm : Measurable drug := drug_contDiff.continuous.measurable
  have hr (i : Fin 3) (x : E 1) :
      (if i = 0 then 2 * (1 - Real.exp (-drug x)) else 1) ∈ Icc (1 : ℝ) 2 := by
    have h1 := exp_neg_drug_le x
    have h2 := Real.exp_pos (-drug x)
    split_ifs <;> constructor <;> linarith
  refine ⟨h.domain, ⟨one_pos, one_pos, one_pos, by norm_num [modelFlux], one_pos, one_pos, one_pos,
      one_pos, one_pos, one_pos, one_pos, one_pos, one_pos⟩, h.heaviside,
    by norm_num [modelFlux, model₀], h.d_measurable, h.d_contDiffOn, h.d_bounded,
    h.d_ge, fun i => ?_, fun i _ _ => ⟨0, fun _ _ _ _ _ _ _ _ => by simp [modelFlux]⟩,
    ⟨one_pos, fun i _ _ x _ _ _ => hr i x⟩, fun j => ?_, fun j => ?_, ?_,
    by norm_num, fun _ => ⟨1, fun t _ x hx w _ => ⟨?_, ?_⟩⟩⟩
  · change Measurable fun p : ℝ × E 1 × (Fin 4 → ℝ) =>
      if i = 0 then 2 * (1 - Real.exp (-drug p.2.1)) else 1
    split_ifs
    · exact ((Real.measurable_exp.comp (hm.comp measurable_snd.fst).neg).const_sub 1).const_mul 2
    · exact measurable_const
  · fin_cases j
    exacts [memLp_top_const _, memLp_top_const _, memLp_top_const _,
      memLp_top_of_bound drug_contDiff.continuous.aestronglyMeasurable 3
        ((ae_restrict_mem measurableSet_ball).mono fun x hx => abs_drug_le hx)]
  · refine ae_of_all _ fun x => ?_
    fin_cases j
    exacts [zero_le_one, le_rfl, le_rfl, zero_le_two.trans (two_le_drug x)]
  · exact (hm.comp measurable_snd.fst).const_div 2
  · change 1 / 2 ≤ 2 / drug x
    rw [le_div_iff₀ (by linarith [two_le_drug x])]
    linarith [drug_le hx]
  · change 2 / drug x ≤ 1
    rw [div_le_one (by linarith [two_le_drug x])]
    exact two_le_drug x

theorem diffusivityHolder_modelFlux : modelFlux.DiffusivityHolder := diffusivityHolder_model₀

theorem consumptionLipschitz_modelFlux : modelFlux.ConsumptionLipschitz :=
  fun _ _ => ⟨0, fun _ _ _ _ _ _ _ _ => by simp [modelFlux]⟩

theorem rate_pos : 0 < rate := div_pos two_pos (Real.smoothTransition.pos_of_pos (by norm_num))

theorem inputBound_modelFlux : modelFlux.InputBound (fun _ _ => rate) 1 rate := by
  refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ae_of_all _ fun _ => rate_pos.le,
    ae_of_all _ fun _ => le_rfl, ?_⟩
  rw [show uncurry modelFlux.s = 0 from rfl, eLpNorm_zero, add_zero,
    show uncurry (fun _ _ => rate : ℝ → E 1 → ℝ) = fun _ => rate from rfl,
    eLpNorm_exponent_top aestronglyMeasurable_const]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ => (Real.norm_of_nonneg rate_pos.le).le)

theorem densities_stateFlux (t : ℝ) (x : E 1) :
    stateFlux.densities t x = ![1, 0, 0, drug x] := rfl

theorem reaction_stateFlux (t : ℝ) (x : E 1) :
    modelFlux.reaction t x (stateFlux.densities t x) = ![0, 0, 0, -2] := by
  have h : drug x ≠ 0 := (two_pos.trans_le (two_le_drug x)).ne'
  rw [densities_stateFlux]
  ext j
  fin_cases j
  · simp [Model.reaction, modelFlux, normalRate, rates₁]
    ring
  · simp [Model.reaction, tumourRate]
  · simp [Model.reaction, modelFlux, model₀, immuneRate]
  · simp [Model.reaction, modelFlux, drugRate, h]

theorem isWeakSolution_stateFlux : modelFlux.IsWeakSolution (fun _ _ => rate) 1 stateFlux := by
  have hr (t : ℝ) (x : E 1) (j : Fin 4) := congrFun (reaction_stateFlux t x) j
  refine ⟨fun t _ => ae_of_all _ fun x j => ?_, ⟨3, fun t _ =>
      (ae_restrict_mem measurableSet_ball).mono fun x hx j => ?_⟩, isL2H1Trace_one,
    isWeakEquation_const 1 _ (fun _ => rfl) (fun t x => hr t x 0) (fun _ _ => rfl),
    isWeakEquation_const 0 _ (fun _ => rfl) (fun t x => hr t x 1) (fun _ _ => rfl),
    isWeakEquation_const 0 _ (fun _ => rfl) (fun t x => hr t x 2) (fun _ _ => rfl),
    isWeakEquation_drug (fun t x => hr t x 3) fun t x => ?_⟩
  · have := two_le_drug x
    rw [densities_stateFlux]
    fin_cases j
    exacts [zero_le_one, le_rfl, le_rfl, zero_le_two.trans this]
  · have := drug_le hx
    rw [densities_stateFlux]
    fin_cases j
    exacts [(by norm_num : (1 : ℝ) ≤ 3), zero_le_three, zero_le_three, this]
  · have h1 : Real.smoothTransition (1 / 2) ≠ 0 := smoothTransition_half_ne_zero
    change rate * Real.smoothTransition (1 - 1 / 2) = 2
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, rate, div_mul_cancel₀ _ h1]

/-- Every weak solution of `modelFlux` on `(0, 1)` for the constant injection rate `rate` has the
same four densities `(1, 0, 0, 2 + x²)` almost everywhere on the cylinder. -/
public theorem flux_unique (Y : State 1) (hY : modelFlux.IsWeakSolution (fun _ _ => rate) 1 Y) :
    ∀ᵐ z ∂cylMeasure 1 Ω₁, Y.densities z.1 z.2 = ![1, 0, 0, 2 + z.2 0 ^ 2] :=
  (weakSolution_unique modelFlux modelFlux_hypotheses diffusivityHolder_modelFlux
    consumptionLipschitz_modelFlux (fun _ _ => rate) inputBound_modelFlux Y stateFlux hY
    isWeakSolution_stateFlux).mono fun z hz => hz.trans (densities_stateFlux z.1 z.2)

/-- A state whose drug concentration stays below `2` almost everywhere is not a weak solution of
`modelFlux` for the rate `rate`. -/
public theorem not_isWeakSolution_of_drug_lt (Y : State 1)
    (hU : ∀ᵐ z ∂cylMeasure 1 Ω₁, Y.U z.1 z.2 < 2) :
    ¬ modelFlux.IsWeakSolution (fun _ _ => rate) 1 Y := by
  intro h
  have : (ae (cylMeasure 1 Ω₁)).NeBot := ae_neBot.2 (cylMeasure_ne_zero one_pos)
  obtain ⟨z, hz, ht⟩ := ((flux_unique _ h).and hU).exists
  have h1 : Y.U z.1 z.2 = 2 + z.2 0 ^ 2 := congrFun hz 3
  linarith [sq_nonneg (z.2 0)]

/-! ### A time-dependent solution without injection -/

theorem inputBound_modelDecay : modelDecay.InputBound (fun _ _ => 0) 1 5 := by
  have hs : ∀ᵐ z ∂cylMeasure 1 Ω₁, z.1 ∈ Ioo (0 : ℝ) 1 :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun z hz => hz.1
  have hm : AEStronglyMeasurable (uncurry modelDecay.s) (cylMeasure 1 Ω₁) := by
    have : Measurable source := by
      unfold source immune tumour
      fun_prop
    exact (this.comp measurable_fst).aestronglyMeasurable
  refine ⟨aestronglyMeasurable_const, hm, ae_of_all _ fun _ => le_rfl, hs.mono fun z hz =>
    (by norm_num : (0 : ℝ) ≤ 3).trans (source_mem hz.1.le).1, ?_⟩
  rw [show uncurry (fun _ _ => 0 : ℝ → E 1 → ℝ) = 0 from rfl, eLpNorm_zero, zero_add]
  refine (eLpNorm_exponent_top hm).trans_le
    (eLpNormEssSup_le_of_ae_bound (hs.mono fun z hz => ?_))
  have h := source_mem hz.1.le
  exact (Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3).trans h.1)).trans_le h.2

/-- Every weak solution of `modelDecay` on `(0, 1)` without injection has the same four densities
almost everywhere on the cylinder as `stateDecay`. -/
theorem decay_unique (Y : State 1) (hY : modelDecay.IsWeakSolution (fun _ _ => 0) 1 Y) :
    ∀ᵐ z ∂cylMeasure 1 Ω₁, Y.densities z.1 z.2 =
      ![0, Real.exp (-z.1) / 8, 2 - Real.exp (-z.1) / 8, 0] := by
  have h := weakSolution_unique modelDecay modelDecay_hypotheses diffusivityHolder_model₀
    consumptionLipschitz_model₀ (fun _ _ => 0) inputBound_modelDecay Y stateDecay hY
    (isGlobalWeakSolution_stateDecay 1 one_pos)
  exact h.mono fun z hz => hz.trans (densities_stateDecay z.1 z.2)

/-- The state with the constant tumour density `1 / 8`, the initial value, is not a weak
solution. -/
theorem not_isWeakSolution_constantTumour : ¬ modelDecay.IsWeakSolution (fun _ _ => 0) 1
    { stateDecay with T := fun _ _ => 1 / 8 } := by
  intro h
  have : (ae (cylMeasure 1 Ω₁)).NeBot := ae_neBot.2 (cylMeasure_ne_zero one_pos)
  have hs : ∀ᵐ z ∂cylMeasure 1 Ω₁, z.1 ∈ Ioo (0 : ℝ) 1 :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).mono fun z hz => hz.1
  obtain ⟨z, hz, ht⟩ := ((decay_unique _ h).and hs).exists
  have h1 : (1 / 8 : ℝ) = Real.exp (-z.1) / 8 := by simpa [State.densities] using congrFun hz 1
  have h2 : Real.exp (-z.1) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
  linarith

end DomainsTest.Biology.CancerGenomics.BoundaryDrugInjectionWeakSolutionUnique
