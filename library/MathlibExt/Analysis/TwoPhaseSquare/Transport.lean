/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Commutator
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing a binary weight in a divergence identity

Choose a smooth function that is locally constant near each phase value and takes the
reciprocal value there. Test with its composition with the smoothed weight, times the
original test. In the extra product-rule term the derivative of the scalar function tends
to zero, while the directional derivative of the smoothing is bounded in square mean.
-/

open MeasureTheory Filter Topology Set Function Metric Real
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {K : Set E} {p q : ℝ} {b : E → E} {d φ : E → ℝ}

private lemma flat_inverse (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ t, t = p ∨ t = q → t * f t = 1 ∧ deriv f t = 0 := by
  have hd := dist_pos.mpr hne
  let r := dist p q / 2
  have hr : 0 < r := half_pos hd
  let P : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let Q : ContDiffBump q := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f (t : ℝ) := p⁻¹ * P t + q⁻¹ * Q t
  have hc : HasCompactSupport f :=
    (P.hasCompactSupport.mul_left (f := fun _ => p⁻¹)).add
      (Q.hasCompactSupport.mul_left (f := fun _ => q⁻¹))
  have h₁ : (⇑P) =ᶠ[𝓝 q] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    rw [P.tsupport_eq, mem_closedBall, dist_comm]
    exact (half_lt_self hd).not_ge
  have h₂ : (⇑Q) =ᶠ[𝓝 p] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    rw [Q.tsupport_eq, mem_closedBall]
    exact (half_lt_self hd).not_ge
  refine ⟨f, (contDiff_const.mul P.contDiff).add (contDiff_const.mul Q.contDiff), hc, ?_⟩
  rintro t (et|et) <;> subst t
  · have e : f =ᶠ[𝓝 p] fun _ => p⁻¹ := by
      filter_upwards [P.eventuallyEq_one, h₂] with t ht ht'
      simp [f, ht, ht']
    rw [e.eq_of_nhds, e.deriv_eq]
    simp [hp.ne']
  · have e : f =ᶠ[𝓝 q] fun _ => q⁻¹ := by
      filter_upwards [Q.eventuallyEq_one, h₁] with t ht ht'
      simp [f, ht, ht']
    rw [e.eq_of_nhds, e.deriv_eq]
    simp [hq.ne']

private lemma pair_zero (hK : IsCompact K) (a v : ℕ → E → ℝ) (C B : ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n x, ‖a n x‖ ≤ C)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => a n x) atTop (𝓝 0))
    (hv : ∀ n, MemLp (v n) 2 (volume.restrict K))
    (hB : ∀ᶠ n in atTop, (∫ x in K, v n x ^ 2) ≤ B) :
    (∀ n, IntegrableOn (fun x => a n x * v n x) K) ∧
      Tendsto (fun n => ∫ x in K, a n x * v n x) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hap (n) : MemLp (a n) 2 (volume.restrict K) :=
    MemLp.of_bound (ha n).aestronglyMeasurable C (Eventually.of_forall (hb n))
  refine ⟨fun n => (hap n).integrable_mul (hv n), ?_⟩
  have hlim : Tendsto (fun n => ∫ x in K, a n x ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := volume.restrict K)]
    refine tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
      (fun n => ((ha n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb n x) 2
    · filter_upwards [ae_restrict_of_ae ht] with x hx
      simpa using hx.pow 2
  have hn {f : E → ℝ} (hf : MemLp f 2 (volume.restrict K)) :
      ‖hf.toLp _‖ ^ 2 = ∫ x in K, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, sq]
  have hl := hlim.sqrt.mul_const (Real.sqrt B)
  rw [Real.sqrt_zero, zero_mul] at hl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hB] with n hBn
  have he : (∫ x in K, a n x * v n x) = ⟪(hap n).toLp _, (hv n).toLp _⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hap n).coeFn_toLp, (hv n).coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy]
  rw [he, Real.norm_eq_abs, ← hn (hap n), Real.sqrt_sq (norm_nonneg _)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le ((hn (hv n)).trans_le hBn)) (norm_nonneg _))

private lemma derivative_mem (hK : IsCompact K) (hb : MemLp b 2) (hφ : ContDiff ℝ ∞ φ) :
    MemLp (fun x => fderiv ℝ φ x (b x)) 2 (volume.restrict K) := by
  have hd := hφ.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have ht : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ((hb.restrict K).norm.const_mul M).mono'
    (ht.comp_aestronglyMeasurable (hd.aestronglyMeasurable.prodMk
      (hb.restrict K).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))

private lemma test_limit (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : MemLp b 2) (hd : Measurable d) (M : ℝ) (hm : ∀ x, ‖d x‖ ≤ M)
    (hdiv : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, d x * fderiv ℝ ψ x (b x)) = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (he : ∀ x, d x * f (d x) = 1 ∧ deriv f (d x) = 0)
    (v : ℕ → E → ℝ) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (d x)))
    (B : ℝ) (hB : ∀ᶠ n in atTop, (∫ x in tsupport φ, (fderiv ℝ (v n) x (b x)) ^ 2) ≤ B) :
    (∫ x, fderiv ℝ φ x (b x)) = 0 := by
  let K := tsupport φ
  have hK : IsCompact K := hc
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  let F (x : E) := fderiv ℝ φ x (b x)
  let G (n : ℕ) (x : E) := fderiv ℝ (v n) x (b x)
  let a (n : ℕ) (x : E) := d x * f (v n x) - 1
  let c (n : ℕ) (x : E) := d x * φ x * deriv f (v n x)
  have hF : MemLp F 2 (volume.restrict K) := derivative_mem hK hb hφ
  have hG (n) : MemLp (G n) 2 (volume.restrict K) := derivative_mem hK hb (hv n)
  obtain ⟨P, hP⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨Q, hQ⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hdf := hf.continuous_deriv (by simp)
  obtain ⟨R, hR⟩ := hfc.deriv.exists_bound_of_continuous hdf
  have ha (n) : Measurable (a n) :=
    (hd.mul (hf.continuous.comp (hv n).continuous).measurable).sub measurable_const
  have hma (n x) : ‖a n x‖ ≤ M * Q + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_one]
    have hM := (norm_nonneg _).trans (hm x)
    exact add_le_add (mul_le_mul (hm x) (hQ _) (norm_nonneg _) hM) le_rfl
  have hta : ∀ᵐ x ∂volume, Tendsto (fun n => a n x) atTop (𝓝 0) := by
    filter_upwards [ht] with x hx
    simpa only [a, comp_def, (he x).1, sub_self] using
      (((hf.continuous.tendsto _).comp hx).const_mul (d x)).sub_const 1
  obtain ⟨hia, hla⟩ := pair_zero hK a (fun _ => F) _ (∫ x in K, F x ^ 2) ha hma hta
    (fun _ => hF) (Eventually.of_forall fun _ => le_rfl)
  have hcm (n) : Measurable (c n) := (hd.mul hφ.continuous.measurable).mul
    (hdf.comp (hv n).continuous).measurable
  have hmc (n x) : ‖c n x‖ ≤ M * P * R := by
    unfold c
    rw [norm_mul, norm_mul]
    have hM := (norm_nonneg _).trans (hm x)
    have hP' := (norm_nonneg _).trans (hP x)
    exact mul_le_mul (mul_le_mul (hm x) (hP x) (norm_nonneg _) hM) (hR _)
      (norm_nonneg _) (mul_nonneg hM hP')
  have htc : ∀ᵐ x ∂volume, Tendsto (fun n => c n x) atTop (𝓝 0) := by
    filter_upwards [ht] with x hx
    simpa only [c, comp_def, (he x).2, mul_zero] using
      ((hdf.tendsto _).comp hx).const_mul (d x * φ x)
  obtain ⟨hic, hlc⟩ := pair_zero hK c G _ B hcm hmc htc hG hB
  have hz (n) : (∫ x in K, F x) + (∫ x in K, a n x * F x) + (∫ x in K, c n x * G n x) = 0 := by
    let ψ := φ * (f ∘ v n)
    have hψ : ContDiff ℝ ∞ ψ := hφ.mul (hf.comp (hv n))
    have hzero := hdiv ψ hψ hc.mul_right
    have hi := hF.integrable (by norm_num)
    have hj : IntegrableOn (fun x => F x + a n x * F x) K := hi.add (hia n)
    rw [← integral_add hi (hia n), ← integral_add hj (hic n), ← hzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
        (f := fun x => d x * fderiv ℝ ψ x (b x)) (fun x hx => by
          have hn : x ∉ tsupport ψ := fun h => hx (tsupport_mul_subset_left h)
          rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply, mul_zero])]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have hdv := ((hf.differentiable (by simp) (v n x)).hasDerivAt.comp_hasFDerivAt x
      (((hv n).differentiable (by simp)) x).hasFDerivAt)
    unfold ψ F G a c
    dsimp only
    rw [(((hφ.differentiable (by simp)) x).hasFDerivAt.mul hdv).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, comp_apply]
    ring
  have hl := ((hla.const_add (∫ x in K, F x)).add hlc)
  rw [add_zero, add_zero] at hl
  have hout : (∫ x in K, F x) = ∫ x, F x := setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by unfold F; rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply])
  change (∫ x, F x) = 0
  rw [← hout]
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (hz n).symm))

/-- Suppose `b` is a measurable `L²` field in the plane, `d` is measurable with values in
two distinct positive reals, and `d b` is distributionally divergence free. For a smooth
compactly supported test `φ`, if the integral over its closed support of the squared translation
error of `b` is bounded by a constant times squared step length for all small translations,
then the divergence of `b` vanishes against `φ`. -/
public lemma binary_transport (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hb : MemLp b 2) (hb' : Measurable b) (hd : Measurable d)
    (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) (hval : ∀ x, d x = p ∨ d x = q)
    (hdiv : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, d x * fderiv ℝ ψ x (b x)) = 0)
    (hstep : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : E),
      (∫ x in tsupport φ, ‖b (x + h) - b x‖ ^ 2) ≤ C * ‖h‖ ^ 2) :
    (∫ x, fderiv ℝ φ x (b x)) = 0 := by
  have hm (x) : ‖d x‖ ≤ max p q := by
    rcases hval x with h|h <;> rw [h] <;> simp [abs_of_pos hp, abs_of_pos hq]
  have hl : LocallyIntegrable d := (memLp_top_of_bound hd.aestronglyMeasurable
    (max p q) (Eventually.of_forall hm)).locallyIntegrable (by simp)
  obtain ⟨v, B, hv, ht, hB⟩ := smooth_transport hl hb hb' hm hdiv hstep
  obtain ⟨f, hf, hfc, he⟩ := flat_inverse hp hq hne
  exact test_limit hφ hc hb hd _ hm hdiv hf hfc (fun x => he _ (hval x)) v hv ht B hB

end MathlibExt.Analysis.TwoPhaseSquare
