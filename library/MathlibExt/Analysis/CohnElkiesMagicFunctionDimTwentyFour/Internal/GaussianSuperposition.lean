/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Superpositions of Gaussians

Let `h` and `z` be almost everywhere strongly measurable complex functions on a measure space with
measure `μ`, such that `z` takes values in the upper half plane almost everywhere and the integrals
of `|h| |z|ᵐ (Im z)⁻ⁿ` are finite for all `m` and `n` (`Admissible`). Let
`superpose μ h z s = ∫ h(t) exp(π i s z(t)) dμ(t)`. Then `x ↦ superpose μ h z (‖x‖²)` is a Schwartz
function on every real inner product space (`Admissible.exists_schwartzMap`). If moreover `μ` is
s-finite and the space has finite dimension `2k`, then the Fourier transform of this function is
given in the same way by the weight `h (i / z)ᵏ` and the path `-1 / z` (`Admissible.fourier`).
-/

open Complex MeasureTheory Filter
open scoped Real SchwartzMap RealInnerProductSpace FourierTransform

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

@[expose] public section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {h z : α → ℂ}

-- The functions `h` and `z` are almost everywhere strongly measurable, `z` takes values in the
-- upper half plane almost everywhere, and all the mixed moments of `|z|` and `1 / Im z` against the
-- weight `|h|` are finite.
structure Admissible (μ : Measure α) (h z : α → ℂ) : Prop where
  weight : AEStronglyMeasurable h μ
  path : AEStronglyMeasurable z μ
  im_pos : ∀ᵐ t ∂μ, 0 < (z t).im
  moment : ∀ m n : ℕ, Integrable (fun t ↦ ‖h t‖ * ‖z t‖ ^ m * ((z t).im⁻¹) ^ n) μ

-- The integral of `h(t) exp(π i s z(t))` with respect to `μ`.
noncomputable def superpose (μ : Measure α) (h z : α → ℂ) (s : ℝ) : ℂ :=
  ∫ t, h t * cexp (π * I * s * z t) ∂μ

end

-- The absolute value of `exp(π i s w)` for real `s`.
public lemma norm_cexp_pi_I (s : ℝ) (w : ℂ) : ‖cexp (π * I * s * w)‖ = rexp (-(π * s * w.im)) := by
  simp [Complex.norm_exp, mul_assoc]

/-- The pairing `x ↦ ⟪x, ·⟫` with complex values. -/
private noncomputable def pairing (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] V →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ V ℝ ℂ ofRealCLM).comp (innerSL ℝ)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {h z : α → ℂ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma Admissible.mul_path (H : Admissible μ h z) :
    Admissible μ (fun t ↦ h t * (2 * π * I * z t)) z where
  weight := H.weight.mul (H.path.const_mul _)
  path := H.path
  im_pos := H.im_pos
  moment m n := by
    refine ((H.moment (m + 1) n).const_mul (2 * π)).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [norm_mul, norm_I, norm_real, Complex.norm_ofNat, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le]
    ring

private lemma Admissible.measurable_term (H : Admissible μ h z) (s : ℝ) :
    AEStronglyMeasurable (fun t ↦ h t * cexp (π * I * s * z t)) μ :=
  H.weight.mul (Complex.continuous_exp.comp_aestronglyMeasurable (H.path.const_mul _))

-- For admissible `h` and `z` and `s ≥ 0`, the integrand of `superpose μ h z s` is integrable.
public lemma Admissible.integrable_term (H : Admissible μ h z) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun t ↦ h t * cexp (π * I * s * z t)) μ := by
  refine (H.moment 0 0).mono' (H.measurable_term s) ?_
  filter_upwards [H.im_pos] with t ht
  rw [norm_mul, norm_cexp_pi_I, pow_zero, pow_zero, mul_one, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma hasFDerivAt_gaussian (w : ℂ) (x : V) :
    HasFDerivAt (fun x : V ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * w))
      ((2 * π * I * w * cexp (π * I * (‖x‖ ^ 2 : ℝ) * w)) • pairing V x) x := by
  have h1 : HasFDerivAt (fun x : V ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) ((2 : ℂ) • pairing V x) x := by
    have h2 := ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    refine h2.congr_fderiv ?_
    ext v
    simp [pairing, two_mul]
  have h3 := ((h1.const_mul (π * I : ℂ)).mul_const w).cexp
  refine h3.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma Admissible.hasFDerivAt (H : Admissible μ h z) (x : V) :
    HasFDerivAt (fun x : V ↦ superpose μ h z (‖x‖ ^ 2))
      (superpose μ (fun t ↦ h t * (2 * π * I * z t)) z (‖x‖ ^ 2) • pairing V x) x := by
  have hb := (H.mul_path.moment 0 0).mul_const (‖pairing V‖ * (‖x‖ + 1))
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x one_pos)
    (F := fun x t ↦ h t * cexp (π * I * (‖x‖ ^ 2 : ℝ) * z t))
    (F' := fun x t ↦ (h t * (2 * π * I * z t) * cexp (π * I * (‖x‖ ^ 2 : ℝ) * z t)) • pairing V x)
    (Eventually.of_forall fun x ↦ H.measurable_term _) (H.integrable_term (sq_nonneg _))
    ((H.mul_path.measurable_term _).smul_const _) ?_ hb
    (Eventually.of_forall fun t y _ ↦ ?_)).congr_fderiv (integral_smul_const _ _)
  · filter_upwards [H.im_pos] with t ht y hy
    have hy1 : ‖y‖ ≤ ‖x‖ + 1 := by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball_iff_norm] at hy
      linarith
    rw [norm_smul, norm_mul, norm_cexp_pi_I, pow_zero, pow_zero, mul_one, mul_one]
    refine mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) ?_ (norm_nonneg _)
      (norm_nonneg _)
    exact ((pairing V).le_opNorm y).trans (by gcongr)
  · refine ((hasFDerivAt_gaussian (z t) y).const_mul (h t)).congr_fderiv ?_
    rw [smul_smul]
    congr 1
    ring

private lemma pow_mul_exp_le (k : ℕ) {y r : ℝ} (hy : 0 < y) (hr : 0 ≤ r) :
    r ^ k * rexp (-(π * r ^ 2 * y)) ≤ 1 + k.factorial / π ^ k * y⁻¹ ^ k := by
  have h0 : 0 ≤ k.factorial / π ^ k * y⁻¹ ^ k := by positivity
  have h1 : rexp (-(π * r ^ 2 * y)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rcases le_total r 1 with hr1 | hr1
  · exact (mul_le_mul (pow_le_one₀ hr hr1) h1 (Real.exp_pos _).le zero_le_one).trans (by linarith)
  · have h2 : (π * r ^ 2 * y) ^ k / k.factorial ≤ rexp (π * r ^ 2 * y) :=
      Real.pow_div_factorial_le_exp _ (by positivity) k
    have h3 : r ^ k ≤ (r ^ 2) ^ k := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hr1 (by omega)
    have h4 : (r ^ 2) ^ k * rexp (-(π * r ^ 2 * y)) ≤ k.factorial / π ^ k * y⁻¹ ^ k := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 h0)
      rw [mul_pow, mul_pow, inv_pow]
      field_simp
    calc r ^ k * rexp (-(π * r ^ 2 * y)) ≤ (r ^ 2) ^ k * rexp (-(π * r ^ 2 * y)) := by gcongr
      _ ≤ _ := h4.trans (by linarith)

private lemma Admissible.decay (H : Admissible μ h z) (k : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ^ k * ‖superpose μ h z (r ^ 2)‖ ≤ C := by
  have hi := (H.moment 0 0).add ((H.moment 0 k).const_mul (k.factorial / π ^ k))
  refine ⟨∫ t, ((fun t ↦ ‖h t‖ * ‖z t‖ ^ 0 * ((z t).im⁻¹) ^ 0) +
    fun t ↦ k.factorial / π ^ k * (‖h t‖ * ‖z t‖ ^ 0 * ((z t).im⁻¹) ^ k)) t ∂μ, fun r hr ↦ ?_⟩
  have hr' : r ^ k = ‖r ^ k‖ := (Real.norm_of_nonneg (by positivity)).symm
  rw [superpose, hr', ← norm_smul, ← integral_smul]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [H.im_pos] with t ht
  have h1 := mul_le_mul_of_nonneg_left (pow_mul_exp_le k ht hr) (norm_nonneg (h t))
  rw [norm_smul, norm_mul, norm_cexp_pi_I, ← hr']
  simp only [Pi.add_apply, pow_zero, mul_one]
  calc _ = ‖h t‖ * (r ^ k * rexp (-(π * r ^ 2 * (z t).im))) := by ring
    _ ≤ _ := h1
    _ = _ := by ring

private lemma Admissible.contDiff_and_decay (n : ℕ) :
    ∀ {h : α → ℂ}, Admissible μ h z → ContDiff ℝ n (fun x : V ↦ superpose μ h z (‖x‖ ^ 2)) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ x : V,
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : V ↦ superpose μ h z (‖x‖ ^ 2)) x‖ ≤ C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h H
  rcases n with _ | n
  · refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (H.hasFDerivAt x).continuousAt), fun k ↦ ?_⟩
    obtain ⟨C, hC⟩ := H.decay k
    exact ⟨C, fun x ↦ by simpa using hC ‖x‖ (norm_nonneg x)⟩
  have hd : fderiv ℝ (fun x : V ↦ superpose μ h z (‖x‖ ^ 2)) =
      fun x ↦ superpose μ (fun t ↦ h t * (2 * π * I * z t)) z (‖x‖ ^ 2) • pairing V x :=
    funext fun x ↦ (H.hasFDerivAt x).fderiv
  have hc : ContDiff ℝ n
      (fun x : V ↦ superpose μ (fun t ↦ h t * (2 * π * I * z t)) z (‖x‖ ^ 2)) :=
    (ih n n.lt_succ_self H.mul_path).1
  have hp : (pairing V).toFun.HasTemperateGrowth := (pairing V).hasTemperateGrowth
  have hp' : ContDiff ℝ n (fun x : V ↦ pairing V x) := (pairing V).contDiff
  refine ⟨?_, fun k ↦ ?_⟩
  · push_cast
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (H.hasFDerivAt x).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact hc.smul hp'
  obtain ⟨l, C, hC0, hC⟩ := hp.norm_iteratedFDeriv_le_uniform n
  have hA : ∀ i : ℕ, ∃ A : ℝ, i ≤ n → ∀ x : V, (1 + ‖x‖) ^ (k + l) * ‖iteratedFDeriv ℝ i
      (fun x : V ↦ superpose μ (fun t ↦ h t * (2 * π * I * z t)) z (‖x‖ ^ 2)) x‖ ≤ A := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨A₁, hA₁⟩ := (ih i (Nat.lt_succ_of_le hi) H.mul_path).2 0
      obtain ⟨A₂, hA₂⟩ := (ih i (Nat.lt_succ_of_le hi) H.mul_path).2 (k + l)
      refine ⟨2 ^ (k + l) * (A₁ + A₂), fun _ x ↦ ?_⟩
      have h1 := hA₁ x
      rw [pow_zero, one_mul] at h1
      have h2 : (1 + ‖x‖) ^ (k + l) ≤ 2 ^ (k + l) * (1 + ‖x‖ ^ (k + l)) := by
        rcases le_total ‖x‖ 1 with hx | hx
        · calc (1 + ‖x‖) ^ (k + l) ≤ 2 ^ (k + l) := by gcongr; linarith
            _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)
        · calc (1 + ‖x‖) ^ (k + l) ≤ (2 * ‖x‖) ^ (k + l) := by gcongr; linarith
            _ = 2 ^ (k + l) * ‖x‖ ^ (k + l) := mul_pow _ _ _
            _ ≤ _ := by gcongr; linarith
      calc _ ≤ 2 ^ (k + l) * (1 + ‖x‖ ^ (k + l)) * _ := by gcongr
        _ = 2 ^ (k + l) * (‖iteratedFDeriv ℝ i _ x‖ +
              ‖x‖ ^ (k + l) * ‖iteratedFDeriv ℝ i _ x‖) := by rw [mul_assoc, add_mul, one_mul]
        _ ≤ _ := by gcongr; exact hA₂ x
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose A hA using hA
  refine ⟨∑ i ∈ Finset.range (n + 1), n.choose i * (C * A i), fun x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_fderiv, hd]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hc hp' x le_rfl)
    (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 := hC (n - i) (Nat.sub_le _ _) x
  calc _ ≤ (1 + ‖x‖) ^ k * (n.choose i * ‖iteratedFDeriv ℝ i _ x‖ * (C * (1 + ‖x‖) ^ l)) := by
        gcongr
        · linarith
        · exact h1
    _ = n.choose i * (C * ((1 + ‖x‖) ^ (k + l) * ‖iteratedFDeriv ℝ i _ x‖)) := by
        rw [pow_add]; ring
    _ ≤ _ := by gcongr; exact hA i hi' x

-- For admissible `h` and `z`, the function `x ↦ superpose μ h z (‖x‖²)` is a Schwartz function.
public lemma Admissible.exists_schwartzMap (H : Admissible μ h z) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ∃ f : 𝓢(V, ℂ), ∀ x, f x = superpose μ h z (‖x‖ ^ 2) :=
  ⟨⟨fun x ↦ superpose μ h z (‖x‖ ^ 2),
    contDiff_infty.mpr fun n ↦ (Admissible.contDiff_and_decay n H).1,
    fun k n ↦ (Admissible.contDiff_and_decay n H).2 k⟩, fun _ ↦ rfl⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private lemma integral_norm_gaussian {k : ℕ} (hV : Module.finrank ℝ V = 2 * k) {w : ℂ}
    (hw : 0 < w.im) : ∫ v : V, ‖cexp (π * I * (‖v‖ ^ 2 : ℝ) * w)‖ = w.im⁻¹ ^ k := by
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (mul_pos Real.pi_pos hw)
  rw [hV, show ((2 * k : ℕ) / 2 : ℝ) = (k : ℕ) by push_cast; ring, Real.rpow_natCast,
    div_mul_cancel_left₀ Real.pi_ne_zero] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [norm_cexp_pi_I]
  congr 1
  ring

private lemma fourier_gaussian {k : ℕ} (hV : Module.finrank ℝ V = 2 * k) {w : ℂ}
    (hw : 0 < w.im) (ξ : V) :
    𝓕 (fun v : V ↦ cexp (π * I * (‖v‖ ^ 2 : ℝ) * w)) ξ =
      (I / w) ^ k * cexp (π * I * (‖ξ‖ ^ 2 : ℝ) * (-1 / w)) := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hb : 0 < (-(π * I * w)).re := by simpa using mul_pos Real.pi_pos hw
  have h1 := fourier_gaussian_innerProductSpace hb ξ
  rw [hV, show ((2 * k : ℕ) / 2 : ℂ) = (k : ℕ) by push_cast; ring, Complex.cpow_natCast] at h1
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  convert h1 using 2
  · funext v
    push_cast
    ring_nf
  · congr 1
    field_simp
    rw [I_sq]
  · congr 1
    rw [mul_div_assoc', div_eq_div_iff hw0 (by simp [hπ, hw0])]
    push_cast
    linear_combination ((π : ℂ) ^ 2 * ‖ξ‖ ^ 2 * w) * I_sq

-- Let `h` and `z` be admissible for an s-finite measure `μ`. In dimension `2k`, the Fourier
-- transform of `x ↦ superpose μ h z (‖x‖²)` is the superposition with weight `h (i / z)ᵏ` and path
-- `-1 / z`.
public lemma Admissible.fourier [SFinite μ] (H : Admissible μ h z) {k : ℕ}
    (hV : Module.finrank ℝ V = 2 * k) (ξ : V) :
    𝓕 (fun x : V ↦ superpose μ h z (‖x‖ ^ 2)) ξ =
      superpose μ (fun t ↦ h t * (I / z t) ^ k) (fun t ↦ -1 / z t) (‖ξ‖ ^ 2) := by
  set F : V → α → ℂ := fun v t ↦
    cexp (↑(-2 * π * ⟪v, ξ⟫) * I) • (h t * cexp (π * I * (‖v‖ ^ 2 : ℝ) * z t)) with hF
  have hn : ∀ v t, ‖F v t‖ = ‖h t‖ * ‖cexp (π * I * (‖v‖ ^ 2 : ℝ) * z t)‖ := fun v t ↦ by
    rw [hF, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]
  have hm : AEStronglyMeasurable (Function.uncurry F) ((volume : Measure V).prod μ) := by
    have c1 : Continuous fun v : V ↦ cexp (↑(-2 * π * ⟪v, ξ⟫) * I) := by fun_prop
    have c2 : Continuous fun v : V ↦ π * I * ((‖v‖ ^ 2 : ℝ) : ℂ) := by fun_prop
    exact (c1.measurable.comp measurable_fst).aestronglyMeasurable.smul
      (H.weight.comp_snd.mul (Complex.continuous_exp.comp_aestronglyMeasurable
        ((c2.measurable.comp measurable_fst).aestronglyMeasurable.mul H.path.comp_snd)))
  have hi : Integrable (Function.uncurry F) ((volume : Measure V).prod μ) := by
    rw [integrable_prod_iff' hm]
    constructor
    · filter_upwards [H.im_pos, hm.prodMk_right] with t ht hmt
      have h1 : Integrable fun v : V ↦ cexp (π * I * (‖v‖ ^ 2 : ℝ) * z t) := by
        have h2 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
          (b := -(π * I * z t)) (by simpa using mul_pos Real.pi_pos ht) 0 0
        refine h2.congr (Eventually.of_forall fun v ↦ ?_)
        simp only [zero_mul, add_zero, neg_neg, ofReal_pow]
        ring_nf
      exact (h1.const_mul (h t)).mono hmt (Eventually.of_forall fun v ↦ by
        simp only [Function.uncurry, hn, norm_mul, le_refl])
    · refine (H.moment 0 k).congr ?_
      filter_upwards [H.im_pos] with t ht
      simp only [Function.uncurry, hn, integral_const_mul, integral_norm_gaussian hV ht, pow_zero,
        mul_one]
  rw [Real.fourier_eq']
  simp only [superpose, ← integral_smul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae ?_
  filter_upwards [H.im_pos] with t ht
  have h2 := fourier_gaussian hV ht ξ
  rw [Real.fourier_eq'] at h2
  rw [mul_assoc, ← h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [smul_eq_mul]
  ring

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
