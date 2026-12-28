/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Entropy from quadratic Prékopa–Leindler

On a finite-dimensional real inner product space, a quadratic Prékopa–Leindler inequality
at a positive scale `τ` for a Borel probability measure gives a logarithmic Sobolev bound for
smooth positive densities of arbitrary finite mass.
-/

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal ContDiff

namespace MathlibExt.Probability

/-- A measure satisfies quadratic Prékopa–Leindler at scale `τ` if interpolation of test
functions with the Gaussian penalty `exp (-t (1-t) ‖x-y‖² / (2τ))` bounds their integrals. -/
@[expose] public def QuadraticPrekopaLeindler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (m : Measure E) (τ : ℝ) : Prop :=
  ∀ {t : ℝ}, 0 < t → t < 1 → ∀ {u v w : E → ℝ≥0∞},
    Measurable u → Measurable v → Measurable w →
    (∀ x y, u x ^ (1 - t) * v y ^ t *
      ENNReal.ofReal (Real.exp (-(t * (1 - t) * ‖x - y‖ ^ 2 / (2 * τ))))
        ≤ w ((1 - t) • x + t • y)) →
    (∫⁻ x, u x ∂m) ^ (1 - t) * (∫⁻ x, v x ∂m) ^ t ≤ ∫⁻ x, w x ∂m

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `C²` function with compact support satisfies
`G y ≤ G z + DG(z) (y - z) + M ‖y - z‖²` for some `M ≥ 0` and all `y, z`. -/
private lemma exists_le_add_fderiv_add_mul_norm_sq {G : E → ℝ} (hG : ContDiff ℝ 2 G)
    (hGc : HasCompactSupport G) :
    ∃ M, 0 ≤ M ∧ ∀ y z, G y ≤ G z + fderiv ℝ G z (y - z) + M * ‖y - z‖ ^ 2 := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hGc.fderiv ℝ)
    (hG.fderiv_right (m := 1) (by norm_num)) (by norm_num)
  refine ⟨K, K.2, fun y z => ?_⟩
  have hdiff : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hb := (convex_closedBall z ‖y - z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => G w - fderiv ℝ G z w) (f' := fun w => fderiv ℝ G w - fderiv ℝ G z)
    (C := K * ‖y - z‖) (x := z) (y := y)
    (fun w _ => ((hdiff w).hasFDerivAt.sub (fderiv ℝ G z).hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => (hK.norm_sub_le w z).trans (by
      gcongr
      simpa [dist_eq_norm] using hw))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  have h2 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hb)
  have hsq : ‖y - z‖ ^ 2 = ‖y - z‖ * ‖y - z‖ := sq _
  rw [map_sub, hsq]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {m : Measure E} [IsProbabilityMeasure m] {τ : ℝ} (hτ : 0 < τ)
    (hm : QuadraticPrekopaLeindler m τ)

/-- `a r + M r² - r² / (2ε) ≤ ε a² / (2 (1 - 2εM))` when `0 < ε` and `2εM < 1`. -/
private lemma mul_add_mul_sq_sub_div_le {ε M a r : ℝ} (hε : 0 < ε) (hεM : 2 * ε * M < 1) :
    a * r + M * r ^ 2 - r ^ 2 / (2 * ε) ≤ ε * a ^ 2 / (2 * (1 - 2 * ε * M)) := by
  set d := 1 - 2 * ε * M with hd
  have h1 : 0 < d := by linarith
  have key : ε * a ^ 2 / (2 * d) - (a * r + M * r ^ 2 - r ^ 2 / (2 * ε)) =
      (d * r - ε * a) ^ 2 / (2 * ε * d) := by
    field_simp
    rw [hd]
    ring
  have : 0 ≤ (d * r - ε * a) ^ 2 / (2 * ε * d) := by positivity
  linarith

/-- `exp s ≤ 1 + s exp s`. -/
private lemma exp_le_one_add_mul_exp (s : ℝ) : Real.exp s ≤ 1 + s * Real.exp s := by
  have h := Real.add_one_le_exp (-s)
  have h2 : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos s]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_of_abs_le {φ : E → ℝ} (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ x, |φ x| ≤ C) : Integrable φ m :=
  Integrable.of_bound hφ.aestronglyMeasurable C
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))

omit [FiniteDimensional ℝ E] in
include hτ hm in
private lemma div_add_mul_le_log_add_of_prekopaLeindler {F a : E → ℝ} {δ K L A M ε : ℝ}
    (hFc : Continuous F) (hac : Continuous a) (hδ : 0 < δ) (hFδ : ∀ x, δ ≤ F x)
    (hFle : ∀ x, F x ≤ K) (hlog : ∀ x, |Real.log (F x)| ≤ L) (ha0 : ∀ x, 0 ≤ a x)
    (haA : ∀ x, a x ≤ A)
    (htay : ∀ y z, Real.log (F y) ≤ Real.log (F z) + a z * ‖y - z‖ + M * ‖y - z‖ ^ 2)
    (hε : 0 < ε) (h2εM : 2 * (ε * τ) * M < 1) (hεL : ε * L < 1) :
    (∫ x, F x * Real.log (F x) ∂m) /
        (∫ x, F x ∂m + ε * ∫ x, F x * Real.log (F x) ∂m) ≤
      Real.log (∫ x, F x ∂m) +
        (1 + ε) * (Real.exp (ε * τ * A ^ 2 / (2 * (1 - 2 * (ε * τ) * M))) / (1 - 2 * (ε * τ) * M)) *
          (τ / 2 * ∫ x, F x * a x ^ 2 ∂m) / ∫ x, F x ∂m := by
  have hFpos : ∀ x, 0 < F x := fun x => hδ.trans_le (hFδ x)
  have hK : 0 ≤ K := (hFpos 0).le.trans (hFle 0)
  have hcl : Continuous fun x => Real.log (F x) := hFc.log fun x => (hFpos x).ne'
  have hiF : Integrable F m :=
    integrable_of_abs_le hFc K fun x => by
      rw [abs_of_pos (hFpos x)]; exact hFle x
  have hiFl : Integrable (fun x => F x * Real.log (F x)) m :=
    integrable_of_abs_le (hFc.mul hcl) (K * L) fun x => by
      rw [abs_mul, abs_of_pos (hFpos x)]
      exact mul_le_mul (hFle x) (hlog x) (abs_nonneg _) hK
  have hiFa : Integrable (fun x => F x * a x ^ 2) m :=
    integrable_of_abs_le (hFc.mul (hac.pow 2)) (K * A ^ 2) fun x => by
      rw [abs_mul, abs_of_pos (hFpos x), abs_of_nonneg (by positivity)]
      exact mul_le_mul (hFle x) (pow_le_pow_left₀ (ha0 x) (haA x) 2) (by positivity) hK
  set Z := ∫ x, F x ∂m with hZ
  set W := ∫ x, F x * Real.log (F x) ∂m with hW
  set B := τ / 2 * ∫ x, F x * a x ^ 2 ∂m with hB
  have hZpos : 0 < Z := by
    have := integral_mono (integrable_const δ) hiF hFδ
    rw [integral_const, probReal_univ, one_smul] at this
    exact hδ.trans_le this
  have hWlow : -L * Z ≤ W := by
    rw [hZ, hW, ← integral_const_mul]
    refine integral_mono (hiF.const_mul _) hiFl fun x => ?_
    have := (abs_le.mp (hlog x)).1
    nlinarith [hFpos x]
  have hB0 : 0 ≤ B :=
    mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg (hFpos x).le (by positivity))
  have hden : 0 < 1 - 2 * (ε * τ) * M := by linarith
  set t := 1 / (1 + ε) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have htε : (1 + ε) * t = 1 := by rw [ht]; field_simp
  have h1t : 1 - t = ε * t := by rw [ht]; field_simp; ring
  set S := ε * τ * A ^ 2 / (2 * (1 - 2 * (ε * τ) * M)) with hS
  set c := Real.exp S / (1 - 2 * (ε * τ) * M) with hc
  have hc0 : 0 < c := by positivity
  have hcv : Continuous fun y => Real.exp ((1 + ε) * Real.log (F y)) :=
    Real.continuous_exp.comp (continuous_const.mul hcl)
  have hcw : Continuous fun z =>
      F z * Real.exp (ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M))) :=
    hFc.mul (Real.continuous_exp.comp ((continuous_const.mul (hac.pow 2)).div_const _))
  have hiv : Integrable (fun y => Real.exp ((1 + ε) * Real.log (F y))) m :=
    integrable_of_abs_le hcv (Real.exp ((1 + ε) * L)) fun y => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hlog y)).2])
  have hsS : ∀ z, ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M)) ≤ S := fun z => by
    rw [hS]
    gcongr
    · exact ha0 z
    · exact haA z
  have hiw : Integrable (fun z =>
      F z * Real.exp (ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M)))) m :=
    integrable_of_abs_le hcw (K * Real.exp S) fun z => by
      rw [abs_of_pos (mul_pos (hFpos z) (Real.exp_pos _))]
      exact mul_le_mul (hFle z) (Real.exp_le_exp.mpr (hsS z)) (Real.exp_pos _).le hK
  -- The hypothesis of Prékopa–Leindler.
  have hyp : ∀ x y : E, (fun _ : E => (1 : ℝ≥0∞)) x ^ (1 - t) *
      (fun y => ENNReal.ofReal (Real.exp ((1 + ε) * Real.log (F y)))) y ^ t *
      ENNReal.ofReal (Real.exp (-(t * (1 - t) * ‖x - y‖ ^ 2 / (2 * τ)))) ≤
      (fun z => ENNReal.ofReal
        (F z * Real.exp (ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M)))))
          ((1 - t) • x + t • y) := by
    intro x y
    set z := (1 - t) • x + t • y with hz
    simp only [ENNReal.one_rpow, one_mul]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht0.le, ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add, ← Real.exp_log (hFpos z), ← Real.exp_add, Real.exp_le_exp]
    have hyz : y - z = (1 - t) • (y - x) := by rw [hz]; module
    have hr : ‖y - z‖ = ε * t * ‖x - y‖ := by
      rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), h1t, norm_sub_rev]
    have hq := mul_add_mul_sq_sub_div_le (a := a z) (r := ‖y - z‖) (mul_pos hε hτ) h2εM
    have e1 : (1 + ε) * Real.log (F y) * t = Real.log (F y) := by
      rw [mul_right_comm, htε, one_mul]
    have e2 : ‖y - z‖ ^ 2 / (2 * (ε * τ)) = t * (1 - t) * ‖x - y‖ ^ 2 / (2 * τ) := by
      rw [hr, h1t]; field_simp
    rw [e1]
    linarith [htay y z]
  have hpl := hm ht0 ht1 measurable_const
    (ENNReal.measurable_ofReal.comp hcv.measurable)
    (ENNReal.measurable_ofReal.comp hcw.measurable) hyp
  simp only [lintegral_const, measure_univ, one_mul, ENNReal.one_rpow, Function.comp_apply] at hpl
  rw [← ofReal_integral_eq_lintegral_ofReal hiv (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hiw
      (ae_of_all _ fun z => (mul_pos (hFpos z) (Real.exp_pos _)).le),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) ht0.le,
    ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun z => (mul_pos (hFpos z) (Real.exp_pos _)).le)] at hpl
  -- Lower bound: `exp ((1 + ε) log F) ≥ F (1 + ε log F)`.
  have hlow : Z + ε * W ≤ ∫ y, Real.exp ((1 + ε) * Real.log (F y)) ∂m := by
    rw [hZ, hW, ← integral_const_mul, ← integral_add hiF (hiFl.const_mul ε)]
    refine integral_mono (hiF.add (hiFl.const_mul ε)) hiv fun y => ?_
    have h1 := Real.add_one_le_exp (ε * Real.log (F y))
    have e : Real.exp ((1 + ε) * Real.log (F y)) = F y * Real.exp (ε * Real.log (F y)) := by
      rw [add_mul, one_mul, Real.exp_add, Real.exp_log (hFpos y)]
    simp only
    rw [e]
    nlinarith [hFpos y]
  -- Upper bound: `F exp s ≤ F (1 + s exp S)`.
  have hup : ∫ z, F z * Real.exp (ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M)))
      ∂m ≤ Z + ε * c * B := by
    have e : Z + ε * c * B = ∫ z, (F z + ε * τ * Real.exp S / (2 * (1 - 2 * (ε * τ) * M)) *
        (F z * a z ^ 2)) ∂m := by
      rw [integral_add hiF (hiFa.const_mul _), integral_const_mul, hB, hc, hZ]
      field_simp
    rw [e]
    refine integral_mono hiw (hiF.add (hiFa.const_mul _)) fun z => ?_
    simp only
    have hs0 : 0 ≤ ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M)) := by positivity
    have h1 := exp_le_one_add_mul_exp (ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M)))
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsS z)) hs0
    have e3 : ε * τ * a z ^ 2 / (2 * (1 - 2 * (ε * τ) * M)) * Real.exp S * F z =
        ε * τ * Real.exp S / (2 * (1 - 2 * (ε * τ) * M)) * (F z * a z ^ 2) := by
      field_simp
    nlinarith [hFpos z]
  -- Combine and take logarithms.
  have hZεW : 0 < Z + ε * W := by nlinarith
  have hpos : 0 < Z + ε * c * B := by
    have : 0 ≤ ε * c * B := mul_nonneg (mul_nonneg hε.le hc0.le) hB0
    linarith
  have hchain : (Z + ε * W) ^ t ≤ Z + ε * c * B :=
    (Real.rpow_le_rpow hZεW.le hlow ht0.le).trans (hpl.trans hup)
  have hlog1 : t * Real.log (Z + ε * W) ≤ Real.log Z + ε * c * B / Z := by
    rw [← Real.log_rpow hZεW]
    refine (Real.log_le_log (Real.rpow_pos_of_pos hZεW _) hchain).trans ?_
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hZpos)
    rw [Real.log_div hpos.ne' hZpos.ne'] at h1
    have e : (Z + ε * c * B) / Z - 1 = ε * c * B / Z := by field_simp; ring
    linarith
  have hlog2 : Real.log Z + ε * W / (Z + ε * W) ≤ Real.log (Z + ε * W) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hZεW hZpos)
    rw [Real.log_div hZεW.ne' hZpos.ne', inv_div] at h1
    have e : 1 - Z / (Z + ε * W) = ε * W / (Z + ε * W) := by field_simp; ring
    linarith
  have h3 : t * (Real.log Z + ε * W / (Z + ε * W)) ≤ Real.log Z + ε * c * B / Z :=
    (mul_le_mul_of_nonneg_left hlog2 ht0.le).trans hlog1
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  rw [← mul_assoc, htε, one_mul] at h4
  have h5 : ε * (W / (Z + ε * W)) ≤ ε * (Real.log Z + (1 + ε) * c * B / Z) := by
    have e1 : ε * W / (Z + ε * W) = ε * (W / (Z + ε * W)) := by ring
    have e2 : (1 + ε) * (Real.log Z + ε * c * B / Z) =
        Real.log Z + ε * (Real.log Z + (1 + ε) * c * B / Z) := by ring
    linarith
  exact le_of_mul_le_mul_left h5 hε

omit [FiniteDimensional ℝ E] in
include hτ hm in
private lemma lintegral_klFun_le_of_hasCompactSupport_sub {F : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ContDiff ℝ 2 F) (hFδ : ∀ x, δ ≤ F x) (hFc : HasCompactSupport fun x => F x - δ) :
    ∫⁻ x, ENNReal.ofReal (klFun (F x)) ∂m ≤
      ENNReal.ofReal (klFun (∫ x, F x ∂m) +
        τ / 2 * ∫ x, ‖fderiv ℝ F x‖ ^ 2 / F x ∂m) := by
  have hFpos : ∀ x, 0 < F x := fun x => hδ.trans_le (hFδ x)
  have hFne : ∀ x, F x ≠ 0 := fun x => (hFpos x).ne'
  have hFcont : Continuous F := hF.continuous
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  -- `G = log F - log δ` is `C²` with compact support, and `DG = DF / F`.
  set G : E → ℝ := fun x => Real.log (F x) - Real.log δ with hG_def
  have hGx : ∀ x, G x = Real.log (F x) - Real.log δ := fun x => rfl
  have hG : ContDiff ℝ 2 G := (hF.log hFne).sub contDiff_const
  have hGc : HasCompactSupport G := hFc.mono fun x hx h => hx (by
    have : F x = δ := by linarith [sub_eq_zero.mp h]
    simp [hGx, this])
  have hDG : ∀ x, fderiv ℝ G x = (F x)⁻¹ • fderiv ℝ F x := fun x =>
    (((hFd x).hasFDerivAt.log (hFne x)).sub_const _).fderiv
  -- Bounds.
  obtain ⟨K₀, hK₀⟩ := (hFcont.sub continuous_const).bounded_above_of_compact_support hFc
  have hFle : ∀ x, F x ≤ δ + K₀ := fun x => by
    have : |F x - δ| ≤ K₀ := by rw [← Real.norm_eq_abs]; exact hK₀ x
    linarith [le_abs_self (F x - δ)]
  have hK : 0 ≤ δ + K₀ := (hFpos 0).le.trans (hFle 0)
  obtain ⟨L₀, hL₀⟩ := hG.continuous.bounded_above_of_compact_support hGc
  have hlog : ∀ x, |Real.log (F x)| ≤ L₀ + |Real.log δ| := fun x => by
    have h1 : |G x| ≤ L₀ := by rw [← Real.norm_eq_abs]; exact hL₀ x
    have : Real.log (F x) = G x + Real.log δ := by rw [hGx]; ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  set L := L₀ + |Real.log δ| with hL_def
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hlog 0)
  have hcDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  obtain ⟨A, hA⟩ := hcDG.bounded_above_of_compact_support (hGc.fderiv ℝ)
  obtain ⟨M, hM0, hM⟩ := exists_le_add_fderiv_add_mul_norm_sq hG hGc
  have htay : ∀ y z, Real.log (F y) ≤
      Real.log (F z) + ‖fderiv ℝ G z‖ * ‖y - z‖ + M * ‖y - z‖ ^ 2 := by
    intro y z
    have h1 := hM y z
    have h2 : fderiv ℝ G z (y - z) ≤ ‖fderiv ℝ G z‖ * ‖y - z‖ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (fderiv ℝ G z).le_opNorm _)
    linarith [hGx y, hGx z]
  -- Integrability.
  have hcl : Continuous fun x => Real.log (F x) := hFcont.log hFne
  have hiF : Integrable F m :=
    integrable_of_abs_le hFcont (δ + K₀) fun x => by
      rw [abs_of_pos (hFpos x)]; exact hFle x
  have hiFl : Integrable (fun x => F x * Real.log (F x)) m :=
    integrable_of_abs_le (hFcont.mul hcl) ((δ + K₀) * L) fun x => by
      rw [abs_mul, abs_of_pos (hFpos x)]
      exact mul_le_mul (hFle x) (hlog x) (abs_nonneg _) hK
  set Z := ∫ x, F x ∂m with hZ
  set W := ∫ x, F x * Real.log (F x) ∂m with hW
  set B := τ / 2 * ∫ x, F x * ‖fderiv ℝ G x‖ ^ 2 ∂m with hB
  have hZδ : δ ≤ Z := by
    have := integral_mono (integrable_const δ) hiF hFδ
    rwa [integral_const, probReal_univ, one_smul] at this
  have hZpos : 0 < Z := hδ.trans_le hZδ
  -- The inequality from Prékopa–Leindler, for small `ε > 0`.
  set ε₀ := 1 / (2 * τ * M + L + 1) with hε₀_def
  have hε₀ : 0 < ε₀ := by positivity
  have key : ∀ ε, 0 < ε → ε < ε₀ → W / (Z + ε * W) ≤ Real.log Z +
      (1 + ε) * (Real.exp (ε * τ * A ^ 2 / (2 * (1 - 2 * (ε * τ) * M))) / (1 - 2 * (ε * τ) * M))
        * B / Z := by
    intro ε hε hεε₀
    have hε1 : ε * (2 * τ * M + L + 1) < 1 := by
      rwa [hε₀_def, lt_div_iff₀ (by positivity)] at hεε₀
    exact div_add_mul_le_log_add_of_prekopaLeindler hτ hm hFcont hcDG.norm hδ hFδ hFle hlog
      (fun _ => norm_nonneg _) hA htay hε (by nlinarith [mul_nonneg hε.le hL0])
      (by nlinarith [mul_nonneg (mul_nonneg hε.le hτ.le) hM0])
  -- Let `ε → 0`.
  have hlim : W / Z ≤ Real.log Z + B / Z := by
    have hf1 : Tendsto (fun ε => W / (Z + ε * W)) (𝓝[>] 0) (𝓝 (W / Z)) := by
      have : ContinuousAt (fun ε : ℝ => W / (Z + ε * W)) 0 :=
        continuousAt_const.div (by fun_prop) (by simp [hZpos.ne'])
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hf2 : Tendsto (fun ε => Real.log Z + (1 + ε) *
        (Real.exp (ε * τ * A ^ 2 / (2 * (1 - 2 * (ε * τ) * M))) / (1 - 2 * (ε * τ) * M)) * B / Z)
          (𝓝[>] 0)
        (𝓝 (Real.log Z + B / Z)) := by
      have : ContinuousAt (fun ε : ℝ => Real.log Z + (1 + ε) *
          (Real.exp (ε * τ * A ^ 2 / (2 * (1 - 2 * (ε * τ) * M))) / (1 - 2 * (ε * τ) * M))
            * B / Z) 0 := by
        fun_prop (disch := norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hf1 hf2
      (by filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using key ε hε.1 hε.2)
  have hWle : W ≤ Z * Real.log Z + B := by
    rw [div_le_iff₀ hZpos, add_mul, div_mul_cancel₀ _ hZpos.ne'] at hlim
    linarith
  -- Back to `klFun`.
  have hik : Integrable (fun x => klFun (F x)) m :=
    ((hiFl.add (integrable_const 1)).sub hiF).congr (ae_of_all _ fun x => by simp [klFun_apply])
  rw [← ofReal_integral_eq_lintegral_ofReal hik (ae_of_all _ fun x => klFun_nonneg (hFpos x).le)]
  apply ENNReal.ofReal_le_ofReal
  have hk : ∫ x, klFun (F x) ∂m = W + 1 - Z := by
    simp only [klFun_apply]
    rw [integral_sub (f := fun x => F x * Real.log (F x) + 1) (hiFl.add (integrable_const 1)) hiF,
      integral_add hiFl (integrable_const 1), integral_const, probReal_univ, one_smul]
  have hrhs : ∫ x, ‖fderiv ℝ F x‖ ^ 2 / F x ∂m =
      ∫ x, F x * ‖fderiv ℝ G x‖ ^ 2 ∂m := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [hDG x, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hFpos x)]
    field_simp [(hFpos x).ne']
  rw [hk, hrhs, klFun_apply]
  linarith

/-- The pointwise estimate behind the cutoff. If `0 ≤ φ ≤ 1`, `0 < f`, `0 < s`, `0 ≤ D' ≤ c s`
and `0 ≤ N ≤ φ² D + f (2 φ D')`, then
`N² / (s + φ² f) ≤ (1 + s) D² / f + 4 c² (s² + s) f`. -/
private lemma sq_div_add_le {φ f s D D' N c : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hf : 0 < f)
    (hs : 0 < s) (hD'0 : 0 ≤ D') (hD' : D' ≤ c * s) (hN0 : 0 ≤ N)
    (hN : N ≤ φ ^ 2 * D + f * (2 * φ * D')) :
    N ^ 2 / (s + φ ^ 2 * f) ≤ (1 + s) * (D ^ 2 / f) + 4 * c ^ 2 * (s ^ 2 + s) * f := by
  have hP : 0 < s + φ ^ 2 * f := by positivity
  set β := φ ^ 2 * D with hβ
  set α := f * (2 * φ * D') with hα
  have hφ2 : φ ^ 2 ≤ 1 := pow_le_one₀ hφ0 hφ1
  have hb : β ^ 2 / (s + φ ^ 2 * f) ≤ D ^ 2 / f := by
    rw [div_le_div_iff₀ hP hf, hβ]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg D) hf.le)
      (mul_nonneg (sq_nonneg φ) (sub_nonneg.mpr hφ2)), mul_nonneg (sq_nonneg D) hs.le]
  have ha : α ^ 2 / (s + φ ^ 2 * f) ≤ 4 * f * D' ^ 2 := by
    rw [div_le_iff₀ hP, hα]
    nlinarith [mul_nonneg (mul_nonneg hf.le (sq_nonneg D')) hs.le]
  have hsq : N ^ 2 ≤ (1 + s) * β ^ 2 + (α ^ 2 + α ^ 2 / s) := by
    have h1 : N ^ 2 ≤ (β + α) ^ 2 := pow_le_pow_left₀ hN0 hN 2
    have h2 : 0 ≤ (s * β - α) ^ 2 / s := by positivity
    have e : (s * β - α) ^ 2 / s = s * β ^ 2 + α ^ 2 / s - 2 * α * β := by
      field_simp
      ring
    nlinarith
  have hD'2 : D' ^ 2 ≤ c ^ 2 * s ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hD'0 hD' 2
  have e2 : (α ^ 2 + α ^ 2 / s) / (s + φ ^ 2 * f) = (1 + 1 / s) * (α ^ 2 / (s + φ ^ 2 * f)) := by
    field_simp
  calc N ^ 2 / (s + φ ^ 2 * f)
      ≤ ((1 + s) * β ^ 2 + (α ^ 2 + α ^ 2 / s)) / (s + φ ^ 2 * f) := by gcongr
    _ = (1 + s) * (β ^ 2 / (s + φ ^ 2 * f)) + (1 + 1 / s) * (α ^ 2 / (s + φ ^ 2 * f)) := by
        rw [add_div, e2, mul_div_assoc]
    _ ≤ (1 + s) * (D ^ 2 / f) + (1 + 1 / s) * (4 * f * (c ^ 2 * s ^ 2)) := by
        gcongr
        exact ha.trans (by gcongr)
    _ = (1 + s) * (D ^ 2 / f) + 4 * c ^ 2 * (s ^ 2 + s) * f := by
        field_simp

/-- For a probability measure satisfying quadratic Prékopa–Leindler at scale `τ > 0`, the
entropy of any smooth, positive, integrable `f` is bounded by `τ / 2` times its Fisher information.
The term `klFun (∫ x, f x ∂m)` allows arbitrary mass. -/
public theorem QuadraticPrekopaLeindler.lintegral_klFun_le (hm : QuadraticPrekopaLeindler m τ)
    (hτ : 0 < τ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfpos : ∀ x, 0 < f x)
    (hfi : Integrable f m) :
    ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂m ≤
      ENNReal.ofReal (klFun (∫ x, f x ∂m)) + ENNReal.ofReal (τ / 2)
        * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂m := by
  by_cases hI : ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂m = (∞ : ℝ≥0∞)
  · rw [hI, ENNReal.mul_top (by positivity), add_top]
    exact le_top
  have hfc : Continuous f := hf.continuous
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hcDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  set g : E → ℝ := fun x => ‖fderiv ℝ f x‖ ^ 2 / f x with hg_def
  have hgc : Continuous g := (hcDf.norm.pow 2).div hfc fun x => (hfpos x).ne'
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (by positivity) (hfpos x).le
  have hge : ∀ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) = ENNReal.ofReal (g x) := fun x => by
    rw [hg_def, ENNReal.ofReal_div_of_pos (hfpos x), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  simp only [hge] at hI ⊢
  have hgi : Integrable g m :=
    (lintegral_ofReal_ne_top_iff_integrable hgc.aestronglyMeasurable (ae_of_all _ hg0)).mp hI
  have hhalf : ENNReal.ofReal (τ / 2) * ∫⁻ x, ENNReal.ofReal (g x) ∂m =
      ENNReal.ofReal (τ / 2 * ∫ x, g x ∂m) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0),
      ENNReal.ofReal_mul (by positivity)]
  rw [hhalf, ← ENNReal.ofReal_add (klFun_nonneg (integral_nonneg (fun x => (hfpos x).le)))
    (mul_nonneg (by positivity) (integral_nonneg hg0))]
  set I := ∫ x, g x ∂m with hI_def
  -- The cutoffs `χ n x = ψ (s n • x)`, with `ψ = 1` on the unit ball and `s n = 1 / (n + 1)`.
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψd : Differentiable ℝ ψ := (ψ.contDiff (n := 1)).differentiable (by simp)
  obtain ⟨c, hc⟩ := ((ψ.contDiff (n := 1)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (ψ.hasCompactSupport.fderiv ℝ)
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs_def
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs1 : ∀ n, s n ≤ 1 := fun n => by
    rw [hs_def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → E → ℝ := fun n x => s n + ψ (s n • x) ^ 2 * f x with hF_def
  have hFcont : ∀ n, Continuous (F n) := fun n =>
    continuous_const.add (((ψ.continuous.comp (continuous_const_smul _)).pow 2).mul hfc)
  -- The derivative of `F n`.
  have hDF : ∀ n x, ‖fderiv ℝ (F n) x‖ ≤ ψ (s n • x) ^ 2 * ‖fderiv ℝ f x‖ +
      f x * (2 * ψ (s n • x) * (c * s n)) := by
    intro n x
    have hχ : HasFDerivAt (fun y => ψ (s n • y))
        ((fderiv ℝ ψ (s n • x)).comp (s n • ContinuousLinearMap.id ℝ E)) x :=
      (hψd _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (s n))
    have hχn : ‖(fderiv ℝ ψ (s n • x)).comp (s n • ContinuousLinearMap.id ℝ E)‖ ≤ c * s n := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hc _) ?_ (norm_nonneg _)
        ((norm_nonneg _).trans (hc 0)))
      refine (norm_smul_le (s n) (ContinuousLinearMap.id ℝ E)).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (hs0 n)]
      exact mul_le_of_le_one_right (hs0 n).le ContinuousLinearMap.norm_id_le
    have hFd := (hasFDerivAt_const (s n) x).add ((hχ.pow 2).mul (hfd x).hasFDerivAt)
    rw [show F n = (fun _ => s n) + (fun y => ψ (s n • y) ^ 2) * f from rfl, hFd.fderiv, zero_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_pos (hfpos x), nsmul_eq_mul, pow_one,
      abs_of_nonneg (by have := ψ.nonneg (x := s n • x); positivity)]
    push_cast
    have h2ψ : 0 ≤ 2 * ψ (s n • x) := by have := ψ.nonneg (x := s n • x); positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hχn h2ψ)
      (hfpos x).le)
  -- The bound on the Fisher information of `F n`.
  have hfish : ∀ n, ∫ x, ‖fderiv ℝ (F n) x‖ ^ 2 / F n x ∂m ≤
      (1 + s n) * I + 4 * c ^ 2 * (s n ^ 2 + s n) * (∫ x, f x ∂m) := by
    intro n
    have hb : ∀ x, ‖fderiv ℝ (F n) x‖ ^ 2 / F n x ≤
        (1 + s n) * g x + 4 * c ^ 2 * (s n ^ 2 + s n) * f x := fun x =>
      sq_div_add_le ψ.nonneg ψ.le_one (hfpos x) (hs0 n)
        (mul_nonneg ((norm_nonneg _).trans (hc 0)) (hs0 n).le) le_rfl (norm_nonneg _) (hDF n x)
    calc ∫ x, ‖fderiv ℝ (F n) x‖ ^ 2 / F n x ∂m
        ≤ ∫ x, ((1 + s n) * g x + 4 * c ^ 2 * (s n ^ 2 + s n) * f x) ∂m :=
          integral_mono_of_nonneg (ae_of_all _ fun x => div_nonneg (by positivity)
            (by have := ψ.nonneg (x := s n • x); have := hfpos x; have := hs0 n; positivity))
            ((hgi.const_mul _).add (hfi.const_mul _)) (ae_of_all _ hb)
      _ = (1 + s n) * I + 4 * c ^ 2 * (s n ^ 2 + s n) * (∫ x, f x ∂m) := by
          rw [integral_add (hgi.const_mul _) (hfi.const_mul _), integral_const_mul,
            integral_const_mul]
  -- The compactly supported case, applied to `F n`.
  have hcore : ∀ n, ∫⁻ x, ENNReal.ofReal (klFun (F n x)) ∂m ≤
      ENNReal.ofReal (klFun (∫ x, F n x ∂m) +
        τ / 2 * ((1 + s n) * I + 4 * c ^ 2 * (s n ^ 2 + s n) * (∫ x, f x ∂m))) := by
    intro n
    have hF2 : ContDiff ℝ 2 (F n) := contDiff_const.add
      (((ψ.contDiff (n := ⊤)).comp (contDiff_id.const_smul _)).pow 2 |>.mul hf |>.of_le (by simp))
    have hFδ : ∀ x, s n ≤ F n x := fun x => by
      have := hfpos x
      simp only [hF_def]
      nlinarith [sq_nonneg (ψ (s n • x))]
    have hFc : HasCompactSupport fun x => F n x - s n :=
      (ψ.hasCompactSupport.comp_smul (hs0 n).ne').mono fun x hx h => hx (by
        simp only [hF_def, h]; ring)
    refine (lintegral_klFun_le_of_hasCompactSupport_sub hτ hm (hs0 n) hF2 hFδ hFc).trans ?_
    gcongr
    exact hfish n
  -- Limits.
  have hpt : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    intro x
    have h1 : Tendsto (fun n => s n + f x) atTop (𝓝 (f x)) := by
      simpa using hs.add_const (f x)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    have hx : s n • x ∈ Metric.closedBall (0 : E) ψ.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hs0 n)]
      change 1 / ((n : ℝ) + 1) * ‖x‖ ≤ 1
      have : ‖x‖ ≤ n + 1 := (Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_succ n))
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact this
    simp only [hF_def, ψ.one_of_mem_closedBall hx, one_pow, one_mul]
  have hFlim : Tendsto (fun n => ∫ x, F n x ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 1 + f x)
      (fun n => (hFcont n).aestronglyMeasurable) ((integrable_const _).add hfi)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ hpt)
    have h1 := ψ.le_one (x := s n • x)
    have h0 := ψ.nonneg (x := s n • x)
    have := hfpos x
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hF_def]; have := hs0 n; positivity)]
    simp only [hF_def]
    nlinarith [hs1 n, pow_le_one₀ h0 h1 (n := 2)]
  have hlim : Tendsto (fun n => klFun (∫ x, F n x ∂m) +
      τ / 2 * ((1 + s n) * I + 4 * c ^ 2 * (s n ^ 2 + s n) * (∫ x, f x ∂m))) atTop
        (𝓝 (klFun (∫ x, f x ∂m) + τ / 2 * I)) := by
    have h1 := (continuous_klFun.tendsto _).comp hFlim
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).add hs).mul (tendsto_const_nhds (x := I))).add
      (((tendsto_const_nhds (x := 4 * c ^ 2)).mul ((hs.pow 2).add hs)).mul
        (tendsto_const_nhds (x := ∫ x, f x ∂m)))
    have h3 := h1.add (h2.const_mul (τ / 2 : ℝ))
    simpa [klFun_one, Function.comp_def] using h3
  have hmeas : ∀ n, Measurable fun x => ENNReal.ofReal (klFun (F n x)) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp (hFcont n).measurable)
  calc ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂m
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (klFun (F n x))) atTop ∂m :=
        lintegral_congr fun x => (((ENNReal.continuous_ofReal.tendsto _).comp
          ((continuous_klFun.tendsto _).comp (hpt x))).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (klFun (F n x)) ∂m) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ liminf (fun n => ENNReal.ofReal (klFun (∫ x, F n x ∂m) +
          τ / 2 * ((1 + s n) * I + 4 * c ^ 2 * (s n ^ 2 + s n) * (∫ x, f x ∂m)))) atTop :=
        liminf_le_liminf (Eventually.of_forall hcore)
    _ = ENNReal.ofReal (klFun (∫ x, f x ∂m) + τ / 2 * I) :=
        ((ENNReal.continuous_ofReal.tendsto _).comp hlim).liminf_eq

end MathlibExt.Probability
