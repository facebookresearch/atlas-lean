/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmegaZetaFourthMomentLeUniform
import MathlibExt.NumberTheory.TotientSigmaDistribution

/-!
# Bounds for `ζ` behind the asymptotic of `2 ^ ω(n)` over squareful `n`

For `1 / 2 ≤ σ ≤ 4 / 5` and `V ≥ 2`, the integral of `‖ζ(σ + it)‖ ^ 4 / (1 + |t|)` over
`[-V, V]` is at most a constant times `(log V) ^ 5`, by
`MetaMathlibExt.zeta_fourth_moment_le_uniform` and partial integration. For `3 / 4 ≤ re z ≤ 3`
and `|im z| ≥ 2`, Euler–Maclaurin bounds `‖ζ(z)‖` by a constant times `(|im z| + 1) ^ (1 / 4)`.
On `re s > 1` the Möbius series bounds `1 / ζ(s)`.
-/

open Complex

namespace MetaMathlibExt.SquarefulTwoPowOmegaAsymptotic.Internal

/-- For `1 < re w`, the norm of `1 / ζ(w)` is at most `1 + (re w - 1)⁻¹`. -/
public theorem norm_inv_riemannZeta_le {w : ℂ} (hw : 1 < w.re) :
    ‖(riemannZeta w)⁻¹‖ ≤ 1 + (w.re - 1)⁻¹ := by
  have he : riemannZeta w * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) w = 1 := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hw
  rw [inv_eq_of_mul_eq_one_right he]
  have hsum : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) w :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hw
  have hb : ∀ n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) w n‖ ≤
      (n : ℝ) ^ (-w.re) := by
    intro n
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -w.re ≠ 0)]
    · rw [ite_eq_right hn, Real.rpow_neg (Nat.cast_nonneg n)]
      have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) h1
  calc ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) w‖
      ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) w n‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-w.re) :=
        hsum.norm.tsum_le_tsum hb (Real.summable_nat_rpow.mpr (by linarith))
    _ ≤ 1 + (w.re - 1)⁻¹ := (card_totient_sigma_ge_div_isBigO.zeta_sum_bounds hw).2


private lemma zeta_norm_neg (σ u : ℝ) :
    ‖riemannZeta (σ + (-u : ℝ) * I)‖ = ‖riemannZeta (σ + u * I)‖ := by
  have : ((σ : ℂ) + ((-u : ℝ) : ℂ) * I) = (starRingEnd ℂ) ((σ : ℂ) + (u : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [this, riemannZeta_conj, Complex.norm_conj]

/-- If `σ ≠ 1` or `u ≠ 0`, then `u ↦ ‖ζ(σ + u i)‖ ^ 4` is continuous at `u`. -/
public theorem continuousAt_norm_riemannZeta_pow_four {σ u : ℝ} (h : σ ≠ 1 ∨ u ≠ 0) :
    ContinuousAt (fun u : ℝ => ‖riemannZeta (σ + u * I)‖ ^ 4) u := by
  have hne : (σ : ℂ) + (u : ℂ) * I ≠ 1 := by
    intro e
    rcases h with h | h
    · exact h (by simpa using congrArg Complex.re e)
    · exact h (by simpa using congrArg Complex.im e)
  have hc : ContinuousAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) u := by fun_prop
  have h2 : ContinuousAt (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * I)) u :=
    ContinuousAt.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta hne).continuousAt hc
  exact h2.norm.pow 4

private lemma moment_div : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ V : ℝ, 2 ≤ V →
    ∫ u in (1 : ℝ)..V, ‖riemannZeta (σ + u * I)‖ ^ 4 / u ≤ K * Real.log V ^ 5 := by
  obtain ⟨C, T₀, hC⟩ := zeta_fourth_moment_le_uniform
  set T₁ : ℝ := max T₀ 2 with hT₁
  set C₀ : ℝ := max C 0 with hC₀def
  set C₁ : ℝ := C₀ * T₁ * (1 + Real.log T₁) ^ 4 + C₀ with hC₁
  have hT₁2 : 2 ≤ T₁ := le_max_right _ _
  have hlogT₁ : 0 ≤ Real.log T₁ := Real.log_nonneg (by linarith)
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨486 * C₁, by positivity, fun σ hσ hσ' V hV => ?_⟩
  set g : ℝ → ℝ := fun u => ‖riemannZeta (σ + u * I)‖ ^ 4 with hg
  have hcont : ContinuousOn g (Set.Ioi 0) := fun u hu =>
    (continuousAt_norm_riemannZeta_pow_four (Or.inr (ne_of_gt hu))).continuousWithinAt
  have hg0 : ∀ u, 0 ≤ g u := fun u => by positivity
  have hgi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    refine hcont.mono fun u hu => ?_
    rcases Set.mem_uIcc.mp hu with h | h
    · exact lt_of_lt_of_le ha h.1
    · exact lt_of_lt_of_le hb h.1
  set G : ℝ → ℝ := fun u => ∫ t in (1 : ℝ)..u, g t with hG
  have hGle : ∀ u : ℝ, 1 ≤ u → G u ≤ C₁ * u * (1 + Real.log u) ^ 4 := by
    intro u hu
    have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
    rcases le_or_gt T₁ u with h | h
    · have := hC σ hσ hσ' u ((le_max_left _ _).trans h)
      calc G u ≤ C * u * Real.log u ^ 4 := this
        _ = C * (u * Real.log u ^ 4) := by ring
        _ ≤ C₀ * (u * Real.log u ^ 4) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C₀ * (u * (1 + Real.log u) ^ 4) := by gcongr; linarith
        _ ≤ C₁ * u * (1 + Real.log u) ^ 4 := by
            rw [hC₁]
            have : 0 ≤ C₀ * T₁ * (1 + Real.log T₁) ^ 4 * (u * (1 + Real.log u) ^ 4) := by
              positivity
            nlinarith
    · have hmono : G u ≤ G T₁ := intervalIntegral.integral_mono_interval le_rfl hu h.le
        (MeasureTheory.ae_of_all _ fun t => hg0 t) (hgi 1 T₁ one_pos (by linarith))
      have hT := hC σ hσ hσ' T₁ (le_max_left _ _)
      have h1 : 1 ≤ u * (1 + Real.log u) ^ 4 :=
        one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))
      calc G u ≤ G T₁ := hmono
        _ ≤ C * T₁ * Real.log T₁ ^ 4 := hT
        _ = C * (T₁ * Real.log T₁ ^ 4) := by ring
        _ ≤ C₀ * (T₁ * Real.log T₁ ^ 4) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C₀ * (T₁ * (1 + Real.log T₁) ^ 4) := by gcongr; linarith
        _ ≤ C₀ * (T₁ * (1 + Real.log T₁) ^ 4) * (u * (1 + Real.log u) ^ 4) :=
            le_mul_of_one_le_right (by positivity) h1
        _ ≤ C₁ * u * (1 + Real.log u) ^ 4 := by
            rw [hC₁]
            have : 0 ≤ C₀ * (u * (1 + Real.log u) ^ 4) := by positivity
            nlinarith
  have hV1 : (1 : ℝ) ≤ V := by linarith
  have hderivG : ∀ x ∈ Set.uIcc 1 V, HasDerivAt G (g x) x := by
    intro x hx
    have hx1 : 1 ≤ x := by
      rw [Set.uIcc_of_le hV1] at hx
      exact hx.1
    exact intervalIntegral.integral_hasDerivAt_right (hgi 1 x one_pos (by linarith))
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x (by change (0 : ℝ) < x; linarith))
      (hcont.continuousAt (isOpen_Ioi.mem_nhds (by change (0 : ℝ) < x; linarith)))
  have hpos : ∀ x ∈ Set.uIcc 1 V, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hV1] at hx
    linarith [hx.1]
  have hu : ∀ x ∈ Set.uIcc 1 V, HasDerivAt (fun t : ℝ => 1 / t) (-1 / x ^ 2) x := by
    intro x hx
    have := hasDerivAt_inv (hpos x hx).ne'
    simpa [one_div, neg_div] using this
  have hcu : ContinuousOn (fun x : ℝ => -1 / x ^ 2) (Set.uIcc 1 V) := by
    intro x hx
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (hpos x hx).ne')).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hderivG
    hcu.intervalIntegrable (hgi 1 V one_pos (by linarith))
  have hG1 : G 1 = 0 := intervalIntegral.integral_same
  have hGc : ContinuousOn G (Set.uIcc 1 V) := fun x hx =>
    (hderivG x hx).continuousAt.continuousWithinAt
  have hL0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hlog2 : (1 : ℝ) / 2 < Real.log V := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log V := Real.log_le_log (by norm_num) hV
    linarith
  -- the integral of `G / x²`
  have hF : ∀ x ∈ Set.uIcc 1 V, HasDerivAt (fun t : ℝ => (1 + Real.log t) ^ 5 / 5)
      ((1 + Real.log x) ^ 4 / x) x := by
    intro x hx
    have h1 := ((Real.hasDerivAt_log (hpos x hx).ne').const_add 1).pow 5
    convert h1.div_const 5 using 1
    field_simp
    ring
  have hFc : ContinuousOn (fun x : ℝ => (1 + Real.log x) ^ 4 / x) (Set.uIcc 1 V) := by
    intro x hx
    exact (((continuousAt_const.add (Real.continuousAt_log (hpos x hx).ne')).pow 4).div
      continuousAt_id (hpos x hx).ne').continuousWithinAt
  have hint5 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hFc.intervalIntegrable
  have hcomp : ∫ x in (1 : ℝ)..V, -(-1 / x ^ 2 * G x) ≤
      ∫ x in (1 : ℝ)..V, C₁ * ((1 + Real.log x) ^ 4 / x) := by
    apply intervalIntegral.integral_mono_on hV1
    · exact ((hcu.mul hGc).neg).intervalIntegrable
    · exact (hFc.const_smul C₁).intervalIntegrable
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have := hGle x hx.1
      rw [show -(-1 / x ^ 2 * G x) = G x / x ^ 2 by ring, div_le_iff₀ (by positivity)]
      calc G x ≤ C₁ * x * (1 + Real.log x) ^ 4 := this
        _ = C₁ * ((1 + Real.log x) ^ 4 / x) * x ^ 2 := by field_simp
  rw [intervalIntegral.integral_const_mul, hint5] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  have hGV := hGle V hV1
  have heq : ∫ u in (1 : ℝ)..V, g u / u = ∫ x in (1 : ℝ)..V, 1 / x * g x :=
    intervalIntegral.integral_congr fun x _ => by ring
  change ∫ u in (1 : ℝ)..V, g u / u ≤ 486 * C₁ * Real.log V ^ 5
  rw [heq, hibp, hG1]
  simp only [Real.log_one, add_zero, one_pow, mul_zero, sub_zero] at hcomp ⊢
  have hVpos : 0 < V := by linarith
  have h3 : 1 + Real.log V ≤ 3 * Real.log V := by linarith
  have hb1 : 1 / V * G V ≤ C₁ * (1 + Real.log V) ^ 4 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hVpos]
    linarith
  have hp : (1 + Real.log V) ^ 4 ≤ (1 + Real.log V) ^ 5 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp5 : (1 + Real.log V) ^ 5 ≤ (3 * Real.log V) ^ 5 :=
    pow_le_pow_left₀ (by linarith) h3 5
  nlinarith [mul_le_mul_of_nonneg_left hp hC₁0, mul_le_mul_of_nonneg_left hp5 hC₁0]

/-- There is `K ≥ 0` with `∫_{-V}^{V} ‖ζ(σ + u i)‖ ^ 4 / (1 + |u|) du ≤ K (log V) ^ 5` for all
`1 / 2 ≤ σ ≤ 4 / 5` and `V ≥ 2`. -/
public theorem exists_integral_norm_riemannZeta_pow_four_div_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 4 / 5 →
    ∀ V : ℝ, 2 ≤ V →
      ∫ u in (-V)..V, ‖riemannZeta (σ + u * I)‖ ^ 4 / (1 + |u|) ≤ K * Real.log V ^ 5 := by
  obtain ⟨K₁, hK₁, hm⟩ := moment_div
  have hcpt : IsCompact ((Set.Icc (1 / 2 : ℝ) (4 / 5)) ×ℂ (Set.Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (f := riemannZeta) (fun s hs => by
    have hs1 : s ≠ 1 := by
      intro h
      have := (Complex.mem_reProdIm.mp hs).1
      rw [h] at this
      norm_num at this
    exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt)
  set M₀ := max M 0
  refine ⟨64 * M₀ ^ 4 + 2 * K₁, by positivity, fun σ hσ hσ' V hV => ?_⟩
  set w : ℝ → ℝ := fun u => ‖riemannZeta (σ + u * I)‖ ^ 4 / (1 + |u|) with hw
  have hwc : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro u
    exact (continuousAt_norm_riemannZeta_pow_four (Or.inl (by linarith : σ ≠ 1))).div (by fun_prop)
      (by positivity)
  have hw_even : ∀ u, w (-u) = w u := by
    intro u
    simp only [hw, zeta_norm_neg, abs_neg]
  have hneg : ∫ u in (-V)..0, w u = ∫ u in (0 : ℝ)..V, w u := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := V) w
    rw [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun u _ => hw_even u
  have hsplit : ∫ u in (-V)..V, w u =
      2 * ((∫ u in (0 : ℝ)..1, w u) + ∫ u in (1 : ℝ)..V, w u) := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (a := -V) (b := 0) (c := V)
      (hwc.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hwc.intervalIntegrable _ _)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := V)
      (hwc.intervalIntegrable (μ := MeasureTheory.volume) _ _) (hwc.intervalIntegrable _ _)
    rw [← e1, hneg, ← e2]
    ring
  have h01 : ∫ u in (0 : ℝ)..1, w u ≤ M₀ ^ 4 := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 1)
      (f := w) (g := fun _ => M₀ ^ 4)
      zero_le_one (hwc.intervalIntegrable _ _) intervalIntegrable_const (fun u hu => by
        have hs : ((σ : ℂ) + (u : ℂ) * I) ∈ (Set.Icc (1 / 2 : ℝ) (4 / 5)) ×ℂ
            (Set.Icc (-1 : ℝ) 1) := by
          rw [Complex.mem_reProdIm]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
          constructor
          · constructor <;> simp <;> linarith
          · constructor <;> simp <;> linarith [hu.1, hu.2]
        have hz := (hM _ hs).trans (le_max_left M 0)
        have h1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
        calc w u ≤ ‖riemannZeta (σ + u * I)‖ ^ 4 := div_le_self (by positivity) h1
          _ ≤ M₀ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hz 4)
    simpa using this
  have h1V : ∫ u in (1 : ℝ)..V, w u ≤ K₁ * Real.log V ^ 5 := by
    refine le_trans (intervalIntegral.integral_mono_on (by linarith)
      (hwc.intervalIntegrable _ _) ?_ fun u hu => ?_) (hm σ hσ (by linarith) V hV)
    · apply ContinuousOn.intervalIntegrable
      intro u hu
      have hu0 : 0 < u := by
        rw [Set.uIcc_of_le (by linarith)] at hu
        linarith [hu.1]
      exact ((continuousAt_norm_riemannZeta_pow_four (Or.inr hu0.ne')).div continuousAt_id
        hu0.ne').continuousWithinAt
    · have hu0 : 0 < u := by linarith [hu.1]
      change ‖riemannZeta (σ + u * I)‖ ^ 4 / (1 + |u|) ≤ ‖riemannZeta (σ + u * I)‖ ^ 4 / u
      apply div_le_div_of_nonneg_left (by positivity) hu0
      rw [abs_of_pos hu0]
      linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log V := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log V := Real.log_le_log (by norm_num) hV
    linarith
  have hl5 : 1 ≤ 32 * Real.log V ^ 5 := by
    have : (1 / 2 : ℝ) ^ 5 ≤ Real.log V ^ 5 := pow_le_pow_left₀ (by norm_num) hlog2.le 5
    norm_num at this
    linarith
  change ∫ u in (-V)..V, w u ≤ (64 * M₀ ^ 4 + 2 * K₁) * Real.log V ^ 5
  rw [hsplit]
  have hM0 : 0 ≤ M₀ ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hl5 hM0]

private lemma sum_rpow_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 4) (w₂ := 3 / 4)
      (p₁ := n) (p₂ := n + 1) (by norm_num) (by norm_num) hn0 hn1.le (by norm_num)
    have ha : ((n : ℝ) + 1) ^ (3 / 4 : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hn1]
      norm_num
    have hb : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
      conv_lhs => rw [show (1 / 4 : ℝ) = 1 + (-(3 / 4)) by norm_num, Real.rpow_add hn1,
        Real.rpow_one]
    have hc : 0 < ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hn1 _
    have hd : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) + 3 / 4) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
      have h1 : (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ (n : ℝ) + 3 / 4 := by
        linarith
      calc (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) *
            ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by rw [mul_assoc, ha, mul_one]
        _ ≤ ((n : ℝ) + 3 / 4) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by gcongr
    rw [hb]
    nlinarith

open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum in
private lemma norm_tail_le {C : ℝ} (hC : ∀ x, ‖bernoulliKernel (2 * 1 + 1) x‖ ≤ C) {s : ℂ}
    (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖powerSumTail 1 (-s) n‖ ≤ C * (n : ℝ) ^ (-s.re - 2) / (s.re + 2) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set a : ℝ := -s.re - 3 with ha_def
  have ha : a < -1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : MeasureTheory.IntegrableOn (fun x : ℝ => C * x ^ a) (Set.Ioi (n : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt ha hn0).const_mul C
  have hexp : (-s - ((2 * 1 + 1 : ℕ) : ℂ)).re = a := by simp [ha_def]
  have hpoint : ∀ x ∈ Set.Ioi (n : ℝ), ‖(x : ℂ) ^ (-s - ((2 * 1 + 1 : ℕ) : ℂ)) *
      (bernoulliKernel (2 * 1 + 1) x : ℂ)‖ ≤ C * x ^ a := by
    intro x hx
    have hxpos : 0 < x := hn0.trans hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hexp, Complex.norm_real]
    calc x ^ a * ‖bernoulliKernel (2 * 1 + 1) x‖ ≤ x ^ a * C :=
          mul_le_mul_of_nonneg_left (hC x) (Real.rpow_nonneg hxpos.le a)
      _ = C * x ^ a := by ring
  have hnorm := MeasureTheory.norm_integral_le_of_norm_le hg
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono hpoint)
  have hint : ∫ x in Set.Ioi (n : ℝ), C * x ^ a = C * (-(n : ℝ) ^ (a + 1) / (a + 1)) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt ha hn0]
  rw [powerSumTail_eq_integral]
  calc _ ≤ ∫ x in Set.Ioi (n : ℝ), C * x ^ a := hnorm
    _ = C * (-(n : ℝ) ^ (a + 1) / (a + 1)) := hint
    _ = C * (n : ℝ) ^ (-s.re - 2) / (s.re + 2) := by
        rw [ha_def]
        have h2 : -s.re - 3 + 1 = -s.re - 2 := by ring
        rw [h2]
        have h3 : (-s.re - 2 : ℝ) ≠ 0 := by linarith
        have h4 : (s.re + 2 : ℝ) ≠ 0 := by linarith
        field_simp
        ring

open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum in
/-- There is `C ≥ 0` with `‖ζ(z)‖ ≤ C (|im z| + 1) ^ (1 / 4)` whenever `3 / 4 ≤ re z ≤ 3` and
`2 ≤ |im z|`. -/
public theorem exists_norm_riemannZeta_le_rpow_quarter :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 3 / 4 ≤ z.re → z.re ≤ 3 →
    2 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * (|z.im| + 1) ^ (1 / 4 : ℝ) := by
  obtain ⟨CB, hCB⟩ := bernoulliKernel_norm_le 1 one_pos
  have hCB0 : 0 ≤ CB := (norm_nonneg _).trans (hCB 0)
  refine ⟨7 + 4 * CB, by positivity, fun z h1 h2 h3 => ?_⟩
  set t := |z.im| with ht
  set n : ℕ := ⌈t⌉₊ with hn
  have htn : t ≤ n := Nat.le_ceil t
  have hnt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hn1 : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith)
  set N : ℝ := (n : ℝ) with hN
  have hN0 : 0 < N := by linarith
  have hz1 : z ≠ 1 := by
    intro h
    have : |z.im| = 0 := by rw [h]; simp
    rw [← ht] at this
    linarith
  have hr : -z ≠ -1 := fun h => hz1 (neg_injective h)
  have hexp := chapter7PowerSum_exact_expansion (-z) 1 n hr one_pos
    (by simp; linarith) hn1
  rw [neg_neg] at hexp
  have hζ : riemannZeta z = chapter7PowerSum (-z) n - chapter7NatCpow n (-z + 1) / (-z + 1) -
      chapter7NatCpow n (-z) / 2 - ∑ j ∈ Finset.range 1, chapter7Entry1Term (-z) n j +
      powerSumRemainderFactor 1 (-z) * powerSumTail 1 (-z) n := by
    rw [hexp]
    ring
  have hpow : ∀ w : ℂ, ‖chapter7NatCpow n w‖ = N ^ w.re := fun w => by
    unfold chapter7NatCpow
    exact Complex.norm_natCast_cpow_of_pos (by omega) w
  have hmono : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) hab
  set q := N ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow (by linarith) (by norm_num)
  have hzn : ‖z‖ ≤ 3 + N := by
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  have hi : ‖chapter7PowerSum (-z) n‖ ≤ 4 * q := by
    unfold chapter7PowerSum
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) (sum_rpow_le n)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    change ‖(k : ℂ) ^ (-z)‖ ≤ (k : ℝ) ^ (-(3 / 4 : ℝ))
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by simp; linarith)
  have hii : ‖chapter7NatCpow n (-z + 1) / (-z + 1)‖ ≤ q := by
    rw [norm_div, hpow]
    have hden : 1 ≤ ‖-z + 1‖ := by
      have := Complex.abs_im_le_norm (-z + 1)
      simp only [Complex.add_im, Complex.neg_im, Complex.one_im, add_zero, abs_neg] at this
      linarith
    rw [div_le_iff₀ (by linarith)]
    calc N ^ (-z + 1).re ≤ q := hmono _ _ (by simp; linarith)
      _ ≤ q * ‖-z + 1‖ := le_mul_of_one_le_right (by linarith) hden
  have hiii : ‖chapter7NatCpow n (-z) / 2‖ ≤ q := by
    rw [norm_div, hpow, Complex.norm_two]
    have : N ^ (-z).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp; linarith)
    linarith
  have hiv : ‖∑ j ∈ Finset.range 1, chapter7Entry1Term (-z) n j‖ ≤ q := by
    simp only [Finset.sum_range_one, chapter7Entry1Term, chapter7FallingGammaRatio]
    norm_num [bernoulli_two, Finset.prod_range_one]
    rw [hpow]
    have he : N ^ (-z - 2 + 1).re ≤ N⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact hmono _ _ (by simp; linarith)
    have hN1 : ‖z‖ * N⁻¹ ≤ 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hN0]
      linarith
    calc 1 / 12 * ‖z‖ * N ^ (-z - 2 + 1).re ≤ 1 / 12 * ‖z‖ * N⁻¹ := by gcongr
      _ ≤ 1 / 12 * 3 := by
          rw [mul_assoc]
          gcongr
      _ ≤ q := by linarith
  have hv : ‖powerSumRemainderFactor 1 (-z) * powerSumTail 1 (-z) n‖ ≤ 4 * CB * q := by
    rw [norm_mul]
    have htail := norm_tail_le hCB (s := z) (by linarith) hn1.le
    have hR : ‖powerSumRemainderFactor 1 (-z)‖ ≤ (‖z‖ + 2) ^ 3 / 6 := by
      rw [powerSumRemainderFactor_eq]
      simp only [chapter7FallingGammaRatio, Finset.prod_range_succ, Finset.prod_range_zero,
        one_mul]
      norm_num [Nat.factorial]
      have e1 : ‖-z - 1‖ ≤ ‖z‖ + 2 := by
        refine (norm_sub_le _ _).trans ?_
        simp
      have e2 : ‖-z - 2‖ ≤ ‖z‖ + 2 := by
        refine (norm_sub_le _ _).trans ?_
        simp
      have e0 : ‖z‖ ≤ ‖z‖ + 2 := by linarith
      calc ‖z‖ * ‖-z - 1‖ * ‖-z - 2‖ / 6 ≤ (‖z‖ + 2) * (‖z‖ + 2) * (‖z‖ + 2) / 6 := by gcongr
        _ = (‖z‖ + 2) ^ 3 / 6 := by ring
    have hz2 : ‖z‖ + 2 ≤ 7 / 2 * N := by linarith
    have hpw : N ^ (3 : ℕ) * N ^ (-z.re - 2) ≤ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN0]
      exact hmono _ _ (by push_cast; linarith)
    have hden : (2 : ℝ) ≤ z.re + 2 := by linarith
    calc ‖powerSumRemainderFactor 1 (-z)‖ * ‖powerSumTail 1 (-z) n‖
        ≤ (‖z‖ + 2) ^ 3 / 6 * (CB * N ^ (-z.re - 2) / (z.re + 2)) := by
          gcongr
      _ ≤ (7 / 2 * N) ^ 3 / 6 * (CB * N ^ (-z.re - 2) / 2) := by
          gcongr
      _ = 343 / 96 * CB * (N ^ (3 : ℕ) * N ^ (-z.re - 2)) := by ring
      _ ≤ 343 / 96 * CB * q := by gcongr
      _ ≤ 4 * CB * q := by
          have : 0 ≤ CB * q := by positivity
          nlinarith
  have hqt : q ≤ (t + 1) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hN0.le hnt.le (by norm_num)
  rw [hζ]
  calc ‖chapter7PowerSum (-z) n - chapter7NatCpow n (-z + 1) / (-z + 1) -
        chapter7NatCpow n (-z) / 2 - ∑ j ∈ Finset.range 1, chapter7Entry1Term (-z) n j +
        powerSumRemainderFactor 1 (-z) * powerSumTail 1 (-z) n‖
      ≤ ‖chapter7PowerSum (-z) n‖ + ‖chapter7NatCpow n (-z + 1) / (-z + 1)‖ +
        ‖chapter7NatCpow n (-z) / 2‖ + ‖∑ j ∈ Finset.range 1, chapter7Entry1Term (-z) n j‖ +
        ‖powerSumRemainderFactor 1 (-z) * powerSumTail 1 (-z) n‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
    _ ≤ 4 * q + q + q + q + 4 * CB * q := by gcongr
    _ = (7 + 4 * CB) * q := by ring
    _ ≤ (7 + 4 * CB) * (t + 1) ^ (1 / 4 : ℝ) := by gcongr

end MetaMathlibExt.SquarefulTwoPowOmegaAsymptotic.Internal
