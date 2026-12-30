/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.Magnitude
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Growth bounds for the coefficient of the equation

For the lower bound, run the usual estimates backwards. A bound on the coefficient bounds
one zero-free solution by Grönwall. Borel–Carathéodory then bounds the logarithm of that
solution, hence the derivative of the descended map. Its prescribed values on the positive
real trace force a lower bound on the coefficient.
-/

@[expose] public section

namespace MathlibExt.Analysis.BankLaine

open _root_.Complex Set Metric Topology ConformalWelding
open Filter hiding join

private lemma borel {h : ℂ → ℂ} (hh : Differentiable ℂ h) {M r : ℝ} (hm : 0 < M) (hr : 0 < r)
    (hb : ∀ z, ‖z‖ ≤ 2 * r → (h z).re ≤ M) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖h w‖ ≤ 2 * M + 3 * ‖h 0‖ := by
  have h₁ : 0 < 2 * r - ‖w‖ := by linarith
  apply (borelCaratheodory (f := h) (R := 2 * r) hm hh.differentiableOn
    (fun z hz => hb z (by simpa [mem_ball] using (mem_ball.mp hz).le)) (by linarith)
    (by rw [mem_ball, dist_zero_right]; linarith : w ∈ ball 0 (2 * r))).trans
  apply add_le_add
  · rw [div_le_iff₀ h₁]
    nlinarith
  · rw [div_le_iff₀ h₁]
    nlinarith [norm_nonneg (h 0)]

private lemma cauchy {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M r : ℝ} (hr : 1 ≤ r)
    (hb : ∀ z, ‖z‖ ≤ 2 * r → ‖f z‖ ≤ M) (w : ℂ) (hw : ‖w‖ ≤ r) : ‖deriv f w‖ ≤ M := by
  rw [← div_one M]
  apply norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hf.diffContOnCl
  intro z hz
  rw [mem_sphere, dist_eq_norm] at hz
  exact hb z (by linarith [norm_le_norm_sub_add z w])

private lemma ode_bound {H u : ℂ → ℂ} (hu : Differentiable ℂ u)
    (he : ∀ z, deriv (deriv u) z + H z * u z = 0) {r M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖z‖ ≤ r → ‖H z‖ ≤ M) (w : ℂ) (hw : ‖w‖ ≤ r) :
    ‖u w‖ ≤ (‖u 0‖ + ‖deriv u 0‖) * Real.exp (r * (1 + M)) := by
  let g (x : ℝ) := (u (x * w), deriv u (x * w))
  let d (x : ℝ) := (deriv u (x * w) * w, deriv (deriv u) (x * w) * w)
  have hd (x : ℝ) : HasDerivAt g (d x) x := by
    have ht : HasDerivAt (fun z : ℂ => z * w) w x := by
      simpa using (hasDerivAt_id' (x : ℂ)).mul_const w
    exact (((hu _).hasDerivAt.comp _ ht).comp_ofReal).prodMk
      (((hu.deriv _).hasDerivAt.comp _ ht).comp_ofReal)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have h₀ : ‖g 0‖ ≤ ‖u 0‖ + ‖deriv u 0‖ := by
    simp only [g, Prod.norm_def, ofReal_zero, zero_mul]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h₁ (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : ‖d x‖ ≤ r * (1 + M) * ‖g x‖ + 0 := by
    let z := (x : ℂ) * w
    have hz : ‖z‖ ≤ r := by
      rw [show z = (x : ℂ) * w from rfl, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hx.2.le).trans hw
    have hr : 0 ≤ r := (norm_nonneg _).trans hw
    have h₂ : ‖deriv u z‖ ≤ ‖g x‖ := le_max_right _ _
    have h₃ : ‖u z‖ ≤ ‖g x‖ := le_max_left _ _
    change max ‖deriv u z * w‖ ‖deriv (deriv u) z * w‖ ≤ _
    rw [add_zero, norm_mul, norm_mul, eq_neg_of_add_eq_zero_left (he z), norm_neg, norm_mul]
    apply max_le
    · calc
        _ ≤ ‖g x‖ * r := mul_le_mul h₂ hw (norm_nonneg _) (norm_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hr hM) (norm_nonneg (g x))]
    · calc
        _ ≤ M * ‖g x‖ * r := mul_le_mul (mul_le_mul (hb z hz) h₃ (norm_nonneg _) hM) hw
          (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg hr (norm_nonneg (g x))]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc.continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) h₀ h₁ 1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_ε0, sub_zero, mul_one] at h
  simpa [g] using (le_trans (show ‖(g 1).1‖ ≤ ‖g 1‖ from le_max_left _ _) h)

private lemma from_ode {F H h : ℂ → ℂ} (hd : Differentiable ℂ F) (hh : Differentiable ℂ h)
    (he : ∀ z, exp (h z) = deriv F z) {u : ℂ → ℂ} (hu : Differentiable ℂ u)
    (hu' : ∀ z, u z = exp (-h z / 2)) (heq : ∀ z, deriv (deriv u) z + H z * u z = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ r M : ℝ, 1 ≤ r → 0 ≤ M → (∀ z, ‖z‖ ≤ r → ‖H z‖ ≤ M) →
      ∀ w, ‖w‖ ≤ r / 2 → ‖F w‖ ≤ Real.exp (K * r * (1 + M)) := by
  let D := ‖u 0‖ + ‖deriv u 0‖
  let A := 4 * D + 4 + 3 * ‖h 0‖
  have hd₀ : 0 ≤ D := by unfold D; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A + ‖F 0‖ + 1, by positivity, fun r M hr hm hb w hw => ?_⟩
  let T := r * (1 + M)
  have hT : r ≤ T := by unfold T; nlinarith
  have hT₁ : 1 ≤ T := hr.trans hT
  have hs : 0 < 2 * (D + T) := by linarith
  have hre (z : ℂ) (hz : ‖z‖ ≤ 2 * (r / 2)) : (-h z).re ≤ 2 * (D + T) := by
    have h₀ := ode_bound hu heq hm hb z (by linarith)
    rw [hu', norm_exp] at h₀
    have hh₁ : Real.exp (-h z / 2).re ≤ Real.exp (D + T) := by
      rw [Real.exp_add]
      exact h₀.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp D)) (Real.exp_pos _).le)
    have hl := Real.exp_le_exp.mp hh₁
    rw [div_ofNat_re] at hl
    linarith
  have hder (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r / 2)) : ‖deriv F z‖ ≤ Real.exp (A * T) := by
    rw [mem_closedBall, dist_zero_right] at hz
    have h₁ := borel hh.neg hs (by linarith : 0 < r / 2) hre hz
    simp only [Pi.neg_apply, norm_neg] at h₁
    rw [← he, norm_exp, Real.exp_le_exp]
    apply (le_abs_self _).trans ((abs_re_le_norm _).trans (h₁.trans ?_))
    unfold A
    nlinarith [mul_le_mul_of_nonneg_left hT₁ hd₀,
      mul_le_mul_of_nonneg_left hT₁ (norm_nonneg (h 0))]
  have h₁ := (convex_closedBall 0 (r / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) hder (mem_closedBall_self (by linarith))
    (show w ∈ closedBall (0 : ℂ) (r / 2) by simpa using hw)
  rw [sub_zero] at h₁
  have h₂ : 1 ≤ Real.exp (A * T) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le (by linarith))
  have h₃ : ‖F w‖ ≤ Real.exp (A * T) * (‖F 0‖ + r) := by
    nlinarith [norm_le_norm_sub_add (F w) (F 0), norm_nonneg (F 0), norm_nonneg w]
  have h₄ : ‖F 0‖ + r ≤ Real.exp ((‖F 0‖ + 1) * T) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [norm_nonneg (F 0)]
  apply h₃.trans
  refine (mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold T
  ring

private lemma large_image {W : Pair} (hw : Sewn W) {F : ℂ → ℂ}
    (hl : ∀ z : ℂ, z.im ≤ 0 → F (W.2 z) = lower z) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℝ in atTop, ∃ w : ℂ, ‖w‖ ≤ r / 2 ∧
      ‖F w‖ = Real.exp (Real.exp (b * r ^ ρ)) := by
  obtain ⟨K, hk, hK⟩ := hw.upper_bound
  have ha : 0 < β.re := by linarith [beta_bounds.1]
  have hρ : 0 < ρ := by linarith [orderBounds.1]
  have hk' : 0 < K := by linarith
  let b := (1 / (4 * K)) ^ ρ
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * K)] with r hr
  let t := b * r ^ ρ
  have hr' : 0 < r := by linarith
  have ht : t = (r / (4 * K)) ^ ρ := by
    unfold t b
    rw [← Real.mul_rpow (by positivity) hr'.le, one_div, inv_mul_eq_div]
  have ht₁ : 1 ≤ t := by
    rw [ht]; exact Real.one_le_rpow ((one_le_div (by positivity)).mpr hr) hρ.le
  refine ⟨W.2 t, ?_, ?_⟩
  · have h := hK (t : ℂ)
    rw [join, ite_eq_right (by simp)] at h
    apply h.trans
    have h₂ : ‖shift t‖ ≤ 2 * t := (shift_bounds _).2.2.trans (by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)]; linarith)
    have h₃ : (2 : ℝ) ^ β.re ≤ 2 := (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) beta_bounds.2.le).trans_eq (Real.rpow_one _)
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h₂ ha.le) hk'.le).trans
    rw [Real.mul_rpow (by norm_num) (by linarith), ht, beta_re,
      Real.rpow_rpow_inv (by positivity) hρ.ne']
    rw [beta_re, ← one_div] at h₃
    field_simp
    linarith
  · rw [hl _ (by simp), lower, norm_exp, ← ofReal_exp, ofReal_re]

/-- At the welding order `ρ`, `exp (c * r ^ ρ)` for `c > 0` eventually exceeds `K * r ^ n`
for each real `K` and natural `n`, by `tendsto_exp_mul_div_rpow_atTop`. -/
theorem beats_power {c : ℝ} (hc : 0 < c) (K : ℝ) (n : ℕ) :
    ∀ᶠ r : ℝ in atTop, K * r ^ n < Real.exp (c * r ^ ρ) := by
  have hρ : 0 < ρ := by linarith [orderBounds.1]
  have h := (tendsto_exp_mul_div_rpow_atTop ((n : ℝ) / ρ) c hc).comp (tendsto_rpow_atTop hρ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_gt_atTop K] with r hr ht
  simpa only [Function.comp_apply, ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hρ.ne',
    Real.rpow_natCast, lt_div_iff₀ (pow_pos hr n)] using ht

/-- Suppose `F` and `h` are entire, `F' = exp h`, and `F` agrees with the lower exponential
model through a sewn pair on the closed lower half-plane. If `u = exp (-h / 2)` is entire and
satisfies `u'' + H u = 0`, then for some `c > 0` and all sufficiently large `r`, every
nonnegative upper bound for `‖H‖` on the closed radius-`r` disc is at least `exp (c * r ^ ρ)`. -/
theorem coefficient_lower {F H h : ℂ → ℂ} {W : Pair} (hw : Sewn W)
    (hl : ∀ z : ℂ, z.im ≤ 0 → F (W.2 z) = lower z)
    (hd : Differentiable ℂ F) (hh : Differentiable ℂ h) (he : ∀ z, exp (h z) = deriv F z)
    {u : ℂ → ℂ} (hu : Differentiable ℂ u) (hu' : ∀ z, u z = exp (-h z / 2))
    (heq : ∀ z, deriv (deriv u) z + H z * u z = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop, ∀ M : ℝ, 0 ≤ M →
      (∀ z, ‖z‖ ≤ r → ‖H z‖ ≤ M) → Real.exp (c * r ^ ρ) ≤ M := by
  obtain ⟨K, hK, hk⟩ := from_ode hd hh he hu hu' heq
  obtain ⟨b, hb, hlarge⟩ := large_image hw hl
  refine ⟨b / 2, half_pos hb, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlarge, beats_power (half_pos hb) (2 * K) 1]
    with r hr h₁ h₂
  intro M hm hM
  obtain ⟨w, hw', hval⟩ := h₁
  have h₃ := Real.exp_le_exp.mp (hval.symm.trans_le (hk r M hr hm hM w hw'))
  let T := Real.exp (b / 2 * r ^ ρ)
  have hT : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity)
  have hT' : 2 * K * r < T := by simpa only [pow_one] using h₂
  have h₄ : T * T ≤ K * r * (1 + M) := by
    unfold T
    rw [← Real.exp_add, show b / 2 * r ^ ρ + b / 2 * r ^ ρ = b * r ^ ρ by ring]
    exact h₃
  change T ≤ M
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K * r)
  nlinarith [mul_le_mul_of_nonneg_right hT'.le (zero_le_one.trans hT),
    mul_le_mul_of_nonneg_left hT (show 0 ≤ K * r by positivity)]

private lemma model_growth (z : ℂ) :
    ‖join (upper, lower) z‖ ≤ Real.exp (Real.exp (4 * ‖z‖ + 4)) := by
  let x := ‖z‖
  let t := Real.exp x
  have hx : 0 ≤ x := norm_nonneg _
  have ht : 1 ≤ t := Real.one_le_exp_iff.mpr hx
  have h₁ : ‖exp z‖ ≤ t := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_re_le_norm _))
  have h₂ : ‖exp (exp z)‖ ≤ Real.exp t := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr (((le_abs_self _).trans (abs_re_le_norm _)).trans h₁)
  have h₃ : 4 * t ^ 2 ≤ Real.exp (4 * x + 4) := by
    have hh : 4 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    have h₄ : t ^ 2 ≤ Real.exp (4 * x) := by
      rw [sq, show t = Real.exp x from rfl, ← Real.exp_add, Real.exp_le_exp]
      linarith
    rw [Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul hh h₄ (sq_nonneg _) (Real.exp_pos _).le
  unfold join
  split
  · change ‖(1 - exp z + exp z ^ 2 / 2) * exp (exp z)‖ ≤ _
    have h₄ : ‖1 - exp z + exp z ^ 2 / 2‖ ≤ 3 * t ^ 2 := by
      apply (norm_add_le _ _).trans
      rw [norm_div, norm_pow, norm_ofNat]
      have h := norm_sub_le (1 : ℂ) (exp z)
      rw [norm_one] at h
      nlinarith [norm_nonneg (exp z)]
    rw [norm_mul]
    refine (mul_le_mul (h₄.trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))) h₂ (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    change _ ≤ Real.exp (4 * x + 4)
    nlinarith
  · exact h₂.trans (Real.exp_le_exp.mpr ((show t ≤ 4 * t ^ 2 by nlinarith).trans h₃))

private lemma entire_growth {W : Pair} (hw : Sewn W) {F : ℂ → ℂ}
    (hu : ∀ z : ℂ, 0 < z.im → F (W.1 z) = upper z)
    (hl : ∀ z : ℂ, z.im ≤ 0 → F (W.2 z) = lower z) (ho : Function.Surjective (join W)) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 1 ≤ r → ∀ z, ‖z‖ ≤ 2 * (2 * (2 * (2 * r))) →
      ‖F z‖ ≤ Real.exp (Real.exp (K * r ^ ρ)) := by
  obtain ⟨B, hb, hinv⟩ := hw.inverse_bound
  have hρ : 0 < ρ := by linarith [orderBounds.1]
  refine ⟨4 * B * 16 ^ ρ + 4, by positivity, fun r hr w h => ?_⟩
  obtain ⟨z, rfl⟩ := ho w
  have h₁ := hinv (16 * r) (by linarith) z (by linarith)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h₁
  have he : F (join W z) = join (upper, lower) z := by
    unfold join
    split
    next hz => exact hu z hz
    next hz => exact hl z (le_of_not_gt hz)
  rw [he]
  apply (model_growth z).trans
  rw [Real.exp_le_exp, Real.exp_le_exp]
  linarith [Real.one_le_rpow hr hρ.le]

/-- Suppose the join of a sewn pair is onto and `F` is entire with the prescribed exponential
models on the open upper and closed lower halves through the pair. If `F' = exp h` with `h`
entire and `H = (h'' - (h')²/2)/2`, then there is `K > 0` such that on all sufficiently large
closed discs of radius `r` centered at zero, `‖H‖` is bounded by `exp (K * r ^ ρ)`. -/
theorem coefficient_upper {F H h : ℂ → ℂ} {W : Pair} (hw : Sewn W)
    (hu : ∀ z : ℂ, 0 < z.im → F (W.1 z) = upper z)
    (hl : ∀ z : ℂ, z.im ≤ 0 → F (W.2 z) = lower z) (ho : Function.Surjective (join W))
    (hd : Differentiable ℂ F) (hh : Differentiable ℂ h) (he : ∀ z, exp (h z) = deriv F z)
    (hH : ∀ z, H z = (deriv (deriv h) z - deriv h z ^ 2 / 2) / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ z, ‖z‖ ≤ r → ‖H z‖ ≤ Real.exp (K * r ^ ρ) := by
  obtain ⟨K, hK, hF⟩ := entire_growth hw hu hl ho
  refine ⟨6 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), beats_power hK (5 + ‖h 0‖) 0] with r hr ht
  let X := Real.exp (K * r ^ ρ)
  rw [pow_zero, mul_one] at ht
  have hX : 5 + ‖h 0‖ ≤ X := ht.le
  have hx : 5 ≤ X := by linarith [norm_nonneg (h 0)]
  have hx' : 0 < X := by linarith
  have h₁ (z : ℂ) (hz : ‖z‖ ≤ 2 * (2 * (2 * r))) : (h z).re ≤ X := by
    apply Real.exp_le_exp.mp
    rw [← norm_exp, he]
    exact cauchy hd (by linarith) (hF r hr) z hz
  have h₂ (z : ℂ) (hz : ‖z‖ ≤ 2 * (2 * r)) : ‖h z‖ ≤ X ^ 2 := by
    apply (borel hh hx' (by linarith) h₁ hz).trans
    nlinarith
  have h₃ := cauchy hh (by linarith) h₂
  intro z hz
  have h₄ := cauchy hh.deriv hr h₃ z hz
  have h₅ := h₃ z (by linarith)
  rw [hH, norm_div, norm_ofNat, mul_assoc, show (6 : ℝ) = ↑(6 : ℕ) by norm_num,
    Real.exp_nat_mul]
  change _ ≤ X ^ 6
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [norm_div, norm_ofNat, norm_pow]
  have h₆ := pow_le_pow_left₀ (norm_nonneg _) h₅ 2
  have h₇ : X ^ 4 ≤ X ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₈ : X ^ 2 ≤ X ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

end MathlibExt.Analysis.BankLaine
