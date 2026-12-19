/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijn
public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
public import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit lower bound for the Dickman function

This module proves `MetaMathlibExt.dickman_ge_rpow_neg_mul` by comparison with a positive
function satisfying the Dickman integral inequality.
-/

open Real

namespace MetaMathlibExt

@[expose] public section

section Helpers

private noncomputable def lower (t : ℝ) : ℝ :=
  exp (-(1.42 : ℝ) * max t 1 * log (max t 1))

private lemma lower_continuous : Continuous lower := by
  unfold lower
  apply Continuous.rexp
  apply Continuous.mul
  · fun_prop
  · apply Continuous.log (by fun_prop)
    intro t
    have := le_max_right t (1 : ℝ)
    linarith

private lemma lower_one {t : ℝ} (ht : t ≤ 1) : lower t = 1 := by
  simp [lower, max_eq_right ht]

private lemma lower_eq {t : ℝ} (ht : 1 ≤ t) :
    lower t = exp (-(1.42 : ℝ) * t * log t) := by
  simp only [lower, max_eq_left ht]

private lemma exp_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ exp t := by
  have h := sum_le_exp_of_nonneg ht 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

private lemma exp_constant : (4 : ℝ) ≤ exp (1.42 : ℝ) := by
  have h := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.42 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma small_exp_bound {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 + (1.42 : ℝ) * (y + 1) ≤
      (1 + (1.42 : ℝ) * (1 - y)) * exp ((1.42 : ℝ) * y) := by
  have h := exp_cubic (show 0 ≤ (1.42 : ℝ) * y by positivity)
  have hfac : 0 ≤ 1 + (1.42 : ℝ) * (1 - y) := by linarith
  have hm := mul_le_mul_of_nonneg_left h hfac
  have hy2 : y ^ 2 ≤ y := by nlinarith
  have hy3 : y ^ 3 ≤ y ^ 2 := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hy4 : y ^ 4 ≤ y ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy1)]
  nlinarith

private lemma large_exp_bound {t : ℝ} (ht : 1 ≤ t) :
    1 + (1.42 : ℝ) * (t + 1) * (1 + log t) ≤ exp ((1.42 : ℝ) * (1 + log t)) := by
  let H : ℝ → ℝ := fun u => exp ((1.42 : ℝ) * (1 + log u)) -
    1 - (1.42 : ℝ) * (u + 1) * (1 + log u)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt H
      ((1.42 : ℝ) / u * exp ((1.42 : ℝ) * (1 + log u)) -
        (1.42 : ℝ) * (1 + log u) - (1.42 : ℝ) * (u + 1) / u) u := by
    dsimp [H]
    have h1 := (((hasDerivAt_log hu.ne').const_add 1).const_mul (1.42 : ℝ)).exp.sub_const 1
    have h2 := (((hasDerivAt_id u).add_const 1).const_mul (1.42 : ℝ)).mul
      ((hasDerivAt_log hu.ne').const_add 1)
    convert h1.sub h2 using 1
    · ext v
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    · simp only [id_eq]
      ring
  have hd0 (u : ℝ) (hu : 1 ≤ u) : 0 ≤ deriv H u := by
    have hu0 : 0 < u := by linarith
    rw [(hd u hu0).deriv]
    have hl : 0 ≤ log u := log_nonneg hu
    have he : u * (3 + log u) ≤ exp ((1.42 : ℝ) * (1 + log u)) := by
      have h := add_one_le_exp ((0.42 : ℝ) * log u)
      have heq : exp ((1.42 : ℝ) * (1 + log u)) =
          exp (1.42 : ℝ) * u * exp ((0.42 : ℝ) * log u) := by
        calc _ = exp (1.42 : ℝ) * exp (log u) * exp ((0.42 : ℝ) * log u) := by
                  rw [← exp_add, ← exp_add]
                  congr 1
                  ring
          _ = _ := by rw [exp_log hu0]
      rw [heq]
      have h0 : 0 ≤ exp ((0.42 : ℝ) * log u) := (exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_right exp_constant
        (mul_nonneg hu0.le h0), mul_le_mul_of_nonneg_left h hu0.le]
    apply nonneg_of_mul_nonneg_left (b := u) _ hu0
    field_simp
    nlinarith
  have hmono : MonotoneOn H (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro u hu
      exact (hd u (by linarith [Set.mem_Ici.mp hu])).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact (hd u (by linarith [Set.mem_Ioi.mp hu])).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact hd0 u (Set.mem_Ioi.mp hu).le
  have hm := hmono (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) ht ht
  have hbase : 0 ≤ H 1 := by
    dsimp [H]
    simp only [log_one, add_zero, mul_one]
    linarith [exp_constant]
  dsimp [H] at hm hbase
  linarith

private lemma lower_tangent {x t a : ℝ} (ht : 1 ≤ t) (htx : t ≤ x)
    (ha : a ≤ log t + 1) :
    lower x * exp ((1.42 : ℝ) * a * (x - t)) ≤ lower t := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < t / x by positivity)
  rw [log_div ht0.ne' hx0.ne'] at h
  have hlog : x * (log x - log t) ≥ x - t := by
    have hm := mul_le_mul_of_nonneg_left h hx0.le
    have heq : x * (t / x - 1) = t - x := by field_simp
    rw [heq] at hm
    linarith
  rw [lower_eq (ht.trans htx), lower_eq ht, ← exp_add, exp_le_exp]
  have hm := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr htx)
  nlinarith

private lemma exp_integral (k x a : ℝ) (hk : k ≠ 0) :
    (∫ t in a..x, exp (k * (x - t))) = (exp (k * (x - a)) - 1) / k := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => exp (k * t)) x,
    intervalIntegral.integral_comp_mul_left exp hk, integral_exp]
  simp only [sub_self, mul_zero, exp_zero, smul_eq_mul]
  ring

private lemma lower_integral {x : ℝ} (hx : 1 ≤ x) :
    x * lower x ≤ ∫ t in (x - 1)..x, lower t := by
  have hi (a b : ℝ) : IntervalIntegrable lower MeasureTheory.volume a b :=
    lower_continuous.intervalIntegrable a b
  by_cases hx2 : x ≤ 2
  · have hsmall := small_exp_bound (show 0 ≤ x - 1 by linarith)
      (show x - 1 ≤ 1 by linarith)
    have hlog : x - 1 ≤ x * log x := by
      have h := log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
      rw [log_div one_ne_zero (show x ≠ 0 by linarith), log_one] at h
      have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ x by linarith)
      have heq : x * (1 / x - 1) = 1 - x := by field_simp
      rw [heq] at hm
      linarith
    have hexp : lower x * exp ((1.42 : ℝ) * (x - 1)) ≤ 1 := by
      rw [lower_eq hx, ← exp_add]
      calc _ ≤ exp 0 := exp_le_exp.mpr (by nlinarith)
        _ = 1 := exp_zero
    have htangent : (∫ t in (1 : ℝ)..x, lower x * exp ((1.42 : ℝ) * (x - t))) ≤
        ∫ t in (1 : ℝ)..x, lower t := by
      apply intervalIntegral.integral_mono_on hx
      · exact (by fun_prop : Continuous (fun t : ℝ =>
          lower x * exp ((1.42 : ℝ) * (x - t)))).intervalIntegrable _ _
      · exact hi _ _
      · intro t ht
        simpa only [mul_one] using lower_tangent (a := 1) ht.1 ht.2
          (by linarith [log_nonneg ht.1])
    rw [intervalIntegral.integral_const_mul, exp_integral _ _ _ (by norm_num)] at htangent
    have hleft : (∫ t in (x - 1)..(1 : ℝ), lower t) = 2 - x := by
      calc _ = ∫ _ in (x - 1)..(1 : ℝ), (1 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [Set.uIcc_of_le (show x - 1 ≤ 1 by linarith)] at ht
              exact lower_one ht.2
        _ = _ := by simp; ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi (x - 1) 1) (hi 1 x)
    rw [hleft] at hadd
    have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ lower x by
      unfold lower; positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 - x by linarith)
    norm_num [div_eq_mul_inv] at htangent
    nlinarith
  · have hx2' : 2 ≤ x := by linarith
    let k : ℝ := (1.42 : ℝ) * (1 + log (x - 1))
    have hk : 0 < k := by
      dsimp [k]
      have := log_nonneg (show 1 ≤ x - 1 by linarith)
      positivity
    have hbound := large_exp_bound (show 1 ≤ x - 1 by linarith)
    have he : x ≤ (exp k - 1) / k := by
      rw [le_div_iff₀ hk]
      dsimp [k]
      nlinarith
    have htangent : (∫ t in (x - 1)..x, lower x * exp (k * (x - t))) ≤
        ∫ t in (x - 1)..x, lower t := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (by fun_prop : Continuous (fun t : ℝ =>
          lower x * exp (k * (x - t)))).intervalIntegrable _ _
      · exact hi _ _
      · intro t ht
        have ha : 1 + log (x - 1) ≤ log t + 1 := by
          have := log_le_log (show 0 < x - 1 by linarith) ht.1
          linarith
        exact lower_tangent (a := 1 + log (x - 1)) (by linarith [ht.1]) ht.2 ha
    rw [intervalIntegral.integral_const_mul, exp_integral _ _ _ hk.ne',
      show x - (x - 1) = (1 : ℝ) by ring, mul_one] at htangent
    simpa only [mul_comm (lower x) x] using
      (mul_le_mul_of_nonneg_left he (show 0 ≤ lower x by
        unfold lower; positivity)).trans htangent

private noncomputable def extension (ρ : ℝ → ℝ) (t : ℝ) : ℝ := ρ (max t 0)

private lemma extension_continuous {ρ : ℝ → ℝ} (hρ : IsDickmanDeBruijn ρ) :
    Continuous (extension ρ) := by
  exact hρ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 0)

private lemma extension_eq {ρ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : extension ρ t = ρ t := by
  simp [extension, max_eq_left ht]

private lemma extension_deriv {ρ : ℝ → ℝ} (hρ : IsDickmanDeBruijn ρ)
    {t : ℝ} (ht : 1 < t) :
    HasDerivAt (extension ρ) (deriv ρ t) t := by
  apply hρ.differentiableAt_of_one_lt ht |>.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0 < t by linarith)] with u hu
  exact extension_eq hu.le

private lemma extension_integral {ρ : ℝ → ℝ} (hρ : IsDickmanDeBruijn ρ)
    {x : ℝ} (hx : 1 ≤ x) :
    x * extension ρ x = ∫ t in (x - 1)..x, extension ρ t := by
  let g := extension ρ
  have hg : Continuous g := extension_continuous hρ
  let J : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, g t
  have hJ : Continuous J := intervalIntegral.continuous_primitive
    (fun a b => hg.intervalIntegrable a b) 0
  have hJd (t : ℝ) : HasDerivAt J (g t) t :=
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  let F : ℝ → ℝ := fun u => u * g u - J u + J (u - 1)
  have hF : Continuous F := (continuous_id.mul hg).sub hJ |>.add
    (hJ.comp (continuous_id.sub continuous_const))
  have hFd (t : ℝ) (ht : 1 < t) : HasDerivAt F 0 t := by
    have hd := (((hasDerivAt_id t).mul (extension_deriv hρ ht)).sub (hJd t)).add
      ((hJd (t - 1)).comp t ((hasDerivAt_id t).sub_const 1))
    have hv : 1 * g t + t * deriv ρ t - g t + g (t - 1) * 1 = 0 := by
      dsimp [g]
      rw [extension_eq (show 0 ≤ t - 1 by linarith)]
      linarith [hρ.delay_eq ht]
    simp only [id_eq] at hd
    rwa [hv] at hd
  have hg1 : g 1 = 1 := by
    rw [show g 1 = ρ 1 from extension_eq zero_le_one]
    exact hρ.eq_one_of_mem_Icc ⟨zero_le_one, le_rfl⟩
  have hJ1 : J 1 = 1 := by
    calc _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [Set.uIcc_of_le zero_le_one] at ht
              rw [show g t = ρ t from extension_eq ht.1]
              exact hρ.eq_one_of_mem_Icc ht
      _ = _ := by simp
  have hF1 : F 1 = 0 := by simp [F, hg1, hJ1, J]
  have hFx : F x = 0 := by
    rcases eq_or_lt_of_le hx with rfl | hx'
    · exact hF1
    · obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope F hx' hF.continuousOn
        (fun t ht => (hFd t ht.1).differentiableAt.differentiableWithinAt)
      rw [(hFd t ht.1).deriv, hF1, sub_zero] at h
      exact (div_eq_zero_iff.mp h.symm).resolve_right (by linarith)
  have hadd : (∫ t in (0 : ℝ)..(x - 1), g t) +
      (∫ t in (x - 1)..x, g t) = ∫ t in (0 : ℝ)..x, g t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 (x - 1)) (hg.intervalIntegrable (x - 1) x)
  dsimp [F, J] at hFx
  change x * g x = ∫ t in (x - 1)..x, g t
  linarith

private lemma lower_le_extension {ρ : ℝ → ℝ} (hρ : IsDickmanDeBruijn ρ)
    {x : ℝ} (hx : 1 ≤ x) : lower x ≤ extension ρ x := by
  let g := extension ρ
  have hg : Continuous g := extension_continuous hρ
  by_contra h
  have hneg : g x - lower x < 0 := by linarith
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0 : ℝ) x).Nonempty from ⟨0, ⟨le_rfl, by linarith⟩⟩)
    ((hg.sub lower_continuous).continuousOn)
  have hmy : g y - lower y < 0 :=
    lt_of_le_of_lt (hmin (show x ∈ Set.Icc (0 : ℝ) x from ⟨by linarith, le_rfl⟩)) hneg
  have hy1 : 1 < y := by
    by_contra hn
    have hy' : y ≤ 1 := le_of_not_gt hn
    have hgy : g y = 1 := by
      rw [show g y = ρ y from extension_eq hy.1]
      exact hρ.eq_one_of_mem_Icc ⟨hy.1, hy'⟩
    rw [hgy, lower_one hy'] at hmy
    linarith
  have hi := intervalIntegral.integral_mono_on (show y - 1 ≤ y by linarith)
    (show IntervalIntegrable (fun _ : ℝ => g y - lower y)
      MeasureTheory.volume (y - 1) y from continuous_const.intervalIntegrable _ _)
    ((hg.sub lower_continuous).intervalIntegrable (y - 1) y)
    (fun t ht => hmin (show t ∈ Set.Icc (0 : ℝ) x from
      ⟨by linarith [ht.1], ht.2.trans hy.2⟩))
  simp only [Pi.sub_apply] at hi
  rw [intervalIntegral.integral_const, intervalIntegral.integral_sub
    (hg.intervalIntegrable _ _) (lower_continuous.intervalIntegrable _ _),
    show y - (y - 1) = (1 : ℝ) by ring, one_smul,
    ← extension_integral hρ hy1.le] at hi
  have hb := lower_integral hy1.le
  have : (y - 1) * (g y - lower y) < 0 := mul_neg_of_pos_of_neg (by linarith) hmy
  nlinarith

end Helpers

/-- **Explicit lower bound for the Dickman function.** Let $\rho$ be a Dickman–de Bruijn
function. Then $\rho(x) \ge x^{-1.42 x}$ for every real $x \ge 1$.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Lemma 2 (`integers-2024-A66-lem-2`). -/
public theorem dickman_ge_rpow_neg_mul {ρ : ℝ → ℝ} (hρ : Real.IsDickmanDeBruijn ρ)
    {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(1.42 : ℝ) * x) ≤ ρ x
    := by
  have h := lower_le_extension hρ hx
  rw [extension_eq (show 0 ≤ x by linarith), lower_eq hx] at h
  rw [rpow_def_of_pos (show 0 < x by linarith)]
  have he : log x * (-(1.42 : ℝ) * x) = -(1.42 : ℝ) * x * log x := by ring
  rw [he]
  exact h

end

end MetaMathlibExt
