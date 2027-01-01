/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.LyapunovExponent

/-!
# Kotani's inequality

The mean distance between the Weyl function of the right half-line and the reflected Weyl
function of the left half-line is controlled by `L / Im z - ∫ Im G`, where `L` is the Lyapunov
exponent and `G` the diagonal Green function.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The Cayley transform `(m - i) / (m + i)`. -/
noncomputable def cay (m : ℂ) : ℂ := (m - I) / (m + I)

private theorem one_le_norm_add_I {m : ℂ} (hm : 0 ≤ m.im) : 1 ≤ ‖m + I‖ := by
  calc (1 : ℝ) ≤ (m + I).im := by simp [hm]
    _ ≤ |(m + I).im| := le_abs_self _
    _ ≤ ‖m + I‖ := Complex.abs_im_le_norm _

/-- If `Im m ≥ 0`, then `m + i ≠ 0`. -/
theorem add_I_ne_zero {m : ℂ} (hm : 0 ≤ m.im) : m + I ≠ 0 := by
  have := one_le_norm_add_I hm
  intro h
  rw [h, norm_zero] at this
  linarith

private theorem norm_le_norm_add_I {m : ℂ} (hm : 0 ≤ m.im) : ‖m‖ ≤ ‖m + I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, I_re, add_zero, add_im, I_im]
  nlinarith

/-- The Cayley transform `cay` maps the upper half-plane into the open unit disc. -/
theorem norm_cay_lt_one {m : ℂ} (hm : 0 < m.im) : ‖cay m‖ < 1 := by
  have h := add_I_ne_zero hm.le
  rw [cay, norm_div, div_lt_one (norm_pos_iff.mpr h), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, I_re, sub_zero, sub_im, I_im, add_re, add_zero, add_im]
  nlinarith

private theorem norm_cay_sub_cay {m n : ℂ} (hm : 0 ≤ m.im) (hn : 0 ≤ n.im) :
    ‖cay m - cay n‖ = 2 * ‖m - n‖ / (‖m + I‖ * ‖n + I‖) := by
  have h1 := add_I_ne_zero hm
  have h2 := add_I_ne_zero hn
  have h3 : cay m - cay n = 2 * I * (m - n) / ((m + I) * (n + I)) := by
    unfold cay
    field_simp
    ring
  rw [h3, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat]
  ring

/-- The integrand of Kotani's inequality, for the values `m` and `q` of the two solutions of the
Riccati recursion at an energy with imaginary part `ε`. -/
noncomputable def kotT (m q : ℂ) (ε : ℝ) : ℝ :=
  1 / (m.im + ε / 2) + 1 / (-q.im - ε / 2) - 4 * ((m - q).im / ‖m - q‖ ^ 2)

/-- The vector `(Re (m - q), Im m + Im q + ε)`, as a complex number. -/
noncomputable def kotW (m q : ℂ) (ε : ℝ) : ℂ :=
  ((m.re - q.re : ℝ) : ℂ) + ((m.im + q.im + ε : ℝ) : ℂ) * I

private theorem kotW_norm_sq (m q : ℂ) (ε : ℝ) :
    ‖kotW m q ε‖ ^ 2 = (m.re - q.re) ^ 2 + (m.im + q.im + ε) ^ 2 := by
  rw [kotW, Complex.sq_norm, Complex.normSq_add_mul_I]

private theorem kot_real_identity {n1 n2 R : ℝ} (h1 : 0 < n1) (h2 : 0 < n2) :
    1 / n1 + 1 / n2 - 4 * ((n1 + n2) / (R ^ 2 + (n1 + n2) ^ 2)) =
      (1 / n1 + 1 / n2) * ((R ^ 2 + (n1 - n2) ^ 2) / (R ^ 2 + (n1 + n2) ^ 2)) := by
  have h3 : R ^ 2 + (n1 + n2) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem kotT_bound {m q : ℂ} {ε : ℝ} (hε : 0 < ε) (hm : 0 < m.im) (hq : q.im < -ε) :
    0 ≤ kotT m q ε ∧ ‖kotW m q ε‖ ^ 2 ≤ kotT m q ε * ‖m - q‖ ^ 3 / 4 := by
  obtain ⟨n1, hn1⟩ : ∃ n1, n1 = m.im + ε / 2 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = -q.im - ε / 2 := ⟨_, rfl⟩
  have h1 : 0 < n1 := by rw [hn1]; positivity
  have h2 : 0 < n2 := by rw [hn2]; linarith
  have him : (m - q).im = n1 + n2 := by rw [Complex.sub_im, hn1, hn2]; ring
  have hsum : m.im + q.im + ε = n1 - n2 := by rw [hn1, hn2]; ring
  obtain ⟨R, hR⟩ : ∃ R, R = m.re - q.re := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ‖m - q‖ := ⟨_, rfl⟩
  have hPsq : P ^ 2 = R ^ 2 + (n1 + n2) ^ 2 := by
    rw [hP, Complex.sq_norm, Complex.normSq_apply, him, Complex.sub_re, hR]; ring
  have hle : n1 + n2 ≤ P := by
    rw [← him, hP]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hPpos : 0 < P := by linarith
  rw [kotT, kotW_norm_sq, ← hn1, ← hn2, him, ← hP, hsum, ← hR, hPsq, kot_real_identity h1 h2,
    ← hPsq]
  have hT1 : 4 / (n1 + n2) ≤ 1 / n1 + 1 / n2 := by
    rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n1 - n2)]
  refine ⟨by positivity, ?_⟩
  calc R ^ 2 + (n1 - n2) ^ 2
      = (4 / (n1 + n2)) * ((R ^ 2 + (n1 - n2) ^ 2) / P ^ 2) * ((n1 + n2) * P ^ 2) / 4 := by
        field_simp
    _ ≤ (1 / n1 + 1 / n2) * ((R ^ 2 + (n1 - n2) ^ 2) / P ^ 2) * (P * P ^ 2) / 4 := by gcongr
    _ = (1 / n1 + 1 / n2) * ((R ^ 2 + (n1 - n2) ^ 2) / P ^ 2) * P ^ 3 / 4 := by ring

private theorem kot_real_ineq {a b P T s W : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hP : 0 ≤ P)
    (hPab : P ≤ a + b) (hT : 0 ≤ T) (hs : 0 < s) (hW : W ^ 2 ≤ T * P ^ 3 / 4) :
    2 * (W / (a * b)) ≤ T / s + s * (a + b) := by
  have habpos : 0 < a * b := by positivity
  have hab2 : a + b ≤ 2 * (a * b) := by nlinarith
  have hx : (W / (a * b)) ^ 2 ≤ T * (a + b) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h3 : P ^ 3 ≤ (a + b) ^ 3 := by gcongr
    have h4 : (a + b) ^ 2 ≤ 4 * (a * b) ^ 2 := by
      calc (a + b) ^ 2 ≤ (2 * (a * b)) ^ 2 := by gcongr
        _ = 4 * (a * b) ^ 2 := by ring
    calc W ^ 2 ≤ T * P ^ 3 / 4 := hW
      _ ≤ T * (a + b) ^ 3 / 4 := by gcongr
      _ = T * (a + b) * ((a + b) ^ 2) / 4 := by ring
      _ ≤ T * (a + b) * (4 * (a * b) ^ 2) / 4 := by gcongr
      _ = T * (a + b) * (a * b) ^ 2 := by ring
  have h5 : 0 ≤ T / s + s * (a + b) := by positivity
  have h6 : (2 * (W / (a * b))) ^ 2 ≤ (T / s + s * (a + b)) ^ 2 := by
    have h7 : T * (a + b) = (T / s) * (s * (a + b)) := by field_simp
    nlinarith [sq_nonneg (T / s - s * (a + b))]
  exact le_of_sq_le_sq h6 h5

/- Pointwise estimate behind Kotani's theorem. -/
private theorem norm_cay_sub_cay_conj_le {m q : ℂ} {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hm : 0 < m.im) (hq : q.im < -ε) :
    ‖cay m - cay (conj q)‖ ≤ kotT m q ε / s + s * (‖m‖ + ‖q‖ + 2) + 2 * ε := by
  obtain ⟨hT0, hW⟩ := kotT_bound hε hm hq
  have hq' : 0 ≤ (conj q).im := by rw [Complex.conj_im]; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ‖m + I‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖conj q + I‖ := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := ha ▸ one_le_norm_add_I hm.le
  have hb1 : 1 ≤ b := hb ▸ one_le_norm_add_I hq'
  have hPab : ‖m - q‖ ≤ a + b := by
    calc ‖m - q‖ ≤ ‖m‖ + ‖q‖ := norm_sub_le _ _
      _ = ‖m‖ + ‖conj q‖ := by rw [RCLike.norm_conj]
      _ ≤ a + b := by
        rw [ha, hb]
        exact add_le_add (norm_le_norm_add_I hm.le) (norm_le_norm_add_I hq')
  have habu : a + b ≤ ‖m‖ + ‖q‖ + 2 := by
    have e1 : a ≤ ‖m‖ + 1 := by
      calc a ≤ ‖m‖ + ‖I‖ := ha ▸ norm_add_le _ _
        _ = ‖m‖ + 1 := by rw [Complex.norm_I]
    have e2 : b ≤ ‖q‖ + 1 := by
      calc b ≤ ‖conj q‖ + ‖I‖ := hb ▸ norm_add_le _ _
        _ = ‖q‖ + 1 := by rw [Complex.norm_I, RCLike.norm_conj]
    linarith
  have hy := kot_real_ineq ha1 hb1 (norm_nonneg _) hPab hT0 hs hW
  have hdiff : ‖m - conj q‖ ≤ ‖kotW m q ε‖ + ε := by
    have h8 : m - conj q = kotW m q ε - ((ε : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [kotW]
      · simp [kotW]
    rw [h8]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  rw [norm_cay_sub_cay hm.le hq', ← ha, ← hb]
  have habpos : 0 < a * b := by positivity
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 hb1
  calc 2 * ‖m - conj q‖ / (a * b) ≤ 2 * (‖kotW m q ε‖ + ε) / (a * b) := by gcongr
    _ = 2 * (‖kotW m q ε‖ / (a * b)) + 2 * ε / (a * b) := by ring
    _ ≤ (kotT m q ε / s + s * (a + b)) + 2 * ε :=
        add_le_add hy (div_le_self (by positivity) hab1)
    _ ≤ kotT m q ε / s + s * (‖m‖ + ‖q‖ + 2) + 2 * ε := by gcongr

section

variable {v : ℝ → ℝ} {B : ℝ}

/- `∫ 1 / (Im m + ε / 2) ≤ 2 L / ε`. -/
private theorem integral_one_div_le (hv : Continuous v) (hp : Function.Periodic v 1)
    (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∫ x in (0 : ℝ)..1, 1 / ((weylM v α x z).im + z.im / 2) ≤ 2 * lyap v α z / z.im := by
  have hc := continuous_weylM_left hv hB α hz
  have him : ∀ x, 0 < (weylM v α x z).im := fun x ↦ weylM_im_pos hB α x hz
  have hc1 : Continuous fun x ↦ Real.log (1 + z.im / (weylM v α x z).im) := by
    refine Continuous.log ?_ fun x ↦ ?_
    · exact continuous_const.add (continuous_const.div (Complex.continuous_im.comp hc)
        fun x ↦ (him x).ne')
    · have := div_pos hz (him x)
      positivity
  have hc2 : Continuous fun x ↦ 1 / ((weylM v α x z).im + z.im / 2) :=
    continuous_const.div ((Complex.continuous_im.comp hc).add continuous_const)
      fun x ↦ (by have := him x; positivity)
  rw [le_div_iff₀ hz, two_mul_lyap hv hp hB α hz, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hc2.mul continuous_const).intervalIntegrable _ _) (hc1.intervalIntegrable _ _) fun x _ ↦ ?_
  have h1 := him x
  have h2 := Real.le_log_one_add_of_nonneg (div_pos hz h1).le
  refine le_trans (le_of_eq ?_) h2
  field_simp
  ring

/-- **Kotani's inequality.** Let `v` be continuous, `1`-periodic, even and bounded by `B`, let
`Im z > 0` and let `s > 0`. The integral over `x ∈ [0, 1]` of
`‖cay (weylM v α x z) - cay (conj (weylStar v α x z))‖` is at most
`4 (L / Im z - Im ∫₀¹ G x z dx) / s + s (2 / Im z + B + ‖z‖ + 2) + 2 Im z`, where `L` is the
Lyapunov exponent at `z` and `G` is the diagonal Green function. -/
theorem integral_norm_cay_sub_cay_le (hv : Continuous v) (hp : Function.Periodic v 1)
    (he : ∀ x, v (-x) = v x) (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ} (hz : 0 < z.im) {s : ℝ}
    (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, ‖cay (weylM v α x z) - cay (conj (weylStar v α x z))‖ ≤
      4 * (lyap v α z / z.im - (∫ x in (0 : ℝ)..1, greenG v α x z).im) / s +
        s * (2 / z.im + B + ‖z‖ + 2) + 2 * z.im := by
  have hc := continuous_weylM_left hv hB α hz
  have hc' := continuous_weylM_left hv hB (-α) hz
  have hcs : Continuous fun x ↦ weylStar v α x z := by
    unfold weylStar
    exact (by fun_prop : Continuous fun x ↦ (v x : ℂ) - z).sub hc'
  have hcG : Continuous fun x ↦ greenG v α x z :=
    continuous_of_continuousOn_prod (continuousOn_greenG_prod hv hB α) hz
  have him : ∀ x, 0 < (weylM v α x z).im := fun x ↦ weylM_im_pos hB α x hz
  have him' : ∀ x, 0 < (weylM v (-α) x z).im := fun x ↦ weylM_im_pos hB (-α) x hz
  have hqim : ∀ x, (weylStar v α x z).im = -z.im - (weylM v (-α) x z).im := by
    intro x; simp [weylStar]
  have hT : ∀ x, kotT (weylM v α x z) (weylStar v α x z) z.im =
      1 / ((weylM v α x z).im + z.im / 2) + 1 / ((weylM v (-α) x z).im + z.im / 2) -
        4 * (greenG v α x z).im := by
    intro x
    have h1 : greenG v α x z = -(weylM v α x z - weylStar v α x z)⁻¹ := by
      rw [greenG, one_div, ← inv_neg, neg_sub]
    rw [kotT, hqim, h1, Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
    ring_nf
  have hc2 : Continuous fun x ↦ 1 / ((weylM v α x z).im + z.im / 2) :=
    continuous_const.div ((Complex.continuous_im.comp hc).add continuous_const)
      fun x ↦ (by have := him x; positivity)
  have hc3 : Continuous fun x ↦ 1 / ((weylM v (-α) x z).im + z.im / 2) :=
    continuous_const.div ((Complex.continuous_im.comp hc').add continuous_const)
      fun x ↦ (by have := him' x; positivity)
  have hc4 : Continuous fun x ↦ 4 * (greenG v α x z).im :=
    continuous_const.mul (Complex.continuous_im.comp hcG)
  have hTc : Continuous fun x ↦ kotT (weylM v α x z) (weylStar v α x z) z.im := by
    simp only [hT]
    exact (hc2.add hc3).sub hc4
  have hTint : ∫ x in (0 : ℝ)..1, kotT (weylM v α x z) (weylStar v α x z) z.im ≤
      4 * (lyap v α z / z.im - (∫ x in (0 : ℝ)..1, greenG v α x z).im) := by
    simp only [hT]
    have i2 : IntervalIntegrable (fun x ↦ 1 / ((weylM v α x z).im + z.im / 2)) volume 0 1 :=
      hc2.intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun x ↦ 1 / ((weylM v (-α) x z).im + z.im / 2)) volume 0 1 :=
      hc3.intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun x ↦ 4 * (greenG v α x z).im) volume 0 1 :=
      hc4.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (i2.add i3) i4, intervalIntegral.integral_add i2 i3,
      intervalIntegral.integral_const_mul]
    have h1 := integral_one_div_le hv hp hB α hz
    have h2 := integral_one_div_le hv hp hB (-α) hz
    rw [lyap_neg hp he] at h2
    have h3 := Complex.imCLM.intervalIntegral_comp_comm
      (hcG.intervalIntegrable (μ := volume) 0 1)
    simp only [Complex.imCLM_apply] at h3
    rw [h3]
    have h4 : 2 * lyap v α z / z.im = 2 * (lyap v α z / z.im) := by ring
    rw [h4] at h1 h2
    linarith
  have hccay : Continuous fun x ↦ ‖cay (weylM v α x z) - cay (conj (weylStar v α x z))‖ := by
    unfold cay
    have hcs' : Continuous fun x ↦ conj (weylStar v α x z) := Complex.continuous_conj.comp hcs
    refine Continuous.norm (Continuous.sub ?_ ?_)
    · exact (hc.sub continuous_const).div (hc.add continuous_const) fun x ↦
        add_I_ne_zero (him x).le
    · refine (hcs'.sub continuous_const).div (hcs'.add continuous_const) fun x ↦
        add_I_ne_zero ?_
      rw [Complex.conj_im]
      linarith [weylStar_im_neg hB α x hz]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpt : ∀ x, ‖cay (weylM v α x z) - cay (conj (weylStar v α x z))‖ ≤
      kotT (weylM v α x z) (weylStar v α x z) z.im / s +
        (s * (2 / z.im + B + ‖z‖ + 2) + 2 * z.im) := by
    intro x
    have h1 := norm_cay_sub_cay_conj_le (m := weylM v α x z) (q := weylStar v α x z) hz hs
      (him x) (by rw [hqim]; linarith [him' x])
    have h2 := norm_weylM_le hB α x hz
    have h3 : ‖weylStar v α x z‖ ≤ B + ‖z‖ + 1 / z.im := by
      unfold weylStar
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
        (norm_weylM_le hB (-α) x hz))
      gcongr
      rw [Complex.norm_real]
      exact hB x
    have h4 : ‖weylM v α x z‖ + ‖weylStar v α x z‖ + 2 ≤ 2 / z.im + B + ‖z‖ + 2 := by
      have : 2 / z.im = 1 / z.im + 1 / z.im := by ring
      linarith
    have h5 : s * (‖weylM v α x z‖ + ‖weylStar v α x z‖ + 2) ≤
        s * (2 / z.im + B + ‖z‖ + 2) := by gcongr
    linarith
  calc ∫ x in (0 : ℝ)..1, ‖cay (weylM v α x z) - cay (conj (weylStar v α x z))‖
      ≤ ∫ x in (0 : ℝ)..1, (kotT (weylM v α x z) (weylStar v α x z) z.im / s +
        (s * (2 / z.im + B + ‖z‖ + 2) + 2 * z.im)) :=
        intervalIntegral.integral_mono_on zero_le_one (hccay.intervalIntegrable _ _)
          (((hTc.div_const s).add continuous_const).intervalIntegrable _ _) fun x _ ↦ hpt x
    _ = (∫ x in (0 : ℝ)..1, kotT (weylM v α x z) (weylStar v α x z) z.im) / s +
        (s * (2 / z.im + B + ‖z‖ + 2) + 2 * z.im) := by
        rw [intervalIntegral.integral_add ((hTc.div_const s).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const]
        simp
    _ ≤ _ := by
        rw [← add_assoc]
        gcongr

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
