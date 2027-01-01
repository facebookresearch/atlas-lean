/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.UnivalentRescaling
public import MathlibExt.Analysis.Complex.DiskKernelEstimate
import MathlibExt.Analysis.Complex.LogDerivativeCover
import MathlibExt.Analysis.Complex.UnivalentLocalMeans
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An integrable majorant for weighted Taylor moments

Use a finite cover adapted to the regular logarithm. On each member, divide the weighted
modulus of the derivative by its anchor weight, and sum these densities over the cover.
-/

public section

open Set Metric MeasureTheory Real
open scoped ComplexConjugate
open MathlibExt.Analysis.UnivalentClassSShared

namespace Complex

local notation "p" => (573 / 1148 : ℝ)
variable {f g : ℂ → ℂ} {R L D : ℝ}

private lemma normalization_le (hg : DifferentiableOn ℂ g (ball 0 1))
    (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ D / (1 - ‖z‖))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (1 - ‖a‖ ^ 2) * ‖deriv f a‖ ≤ 2 * (1 + D) * rexp (g a).re := by
  have h1 := mem_ball_zero_iff.mp ha
  have h := ((hasDerivAt_id' a).fun_mul (hg.hasDerivAt (isOpen_ball.mem_nhds ha)).cexp
    ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds ha) he)
  have hn : ‖deriv f a‖ ≤ (1 + ‖deriv g a‖) * rexp (g a).re := by
    rw [h.deriv, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_exp]
    linarith [mul_le_of_le_one_left (mul_nonneg (Real.exp_pos (g a).re).le
      (norm_nonneg (deriv g a))) h1.le]
  have hv := (le_div_iff₀ (sub_pos.mpr h1)).mp (hd a ha)
  refine (mul_le_mul_of_nonneg_left hn
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h1.le))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [mul_nonneg (sq_nonneg (1 - ‖a‖)) (norm_nonneg (deriv g a)), norm_nonneg a]

private lemma rescale_anchor {a z : ℂ} (hr : 1 / 2 ≤ R) (hr1 : R < 1) (ha : ‖a‖ ≤ R ^ 2)
    (hz : ‖z - a‖ ≤ 4 * (1 - ‖a‖)) :
    ‖a / R‖ < 1 ∧ 1 - ‖a‖ ≤ 2 * (1 - ‖a / R‖) ∧ ‖z - a / R‖ ≤ 10 * (1 - ‖a / R‖) := by
  have hr0 : 0 < R := by linarith
  have hu : ‖a / R‖ * R = ‖a‖ := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_mul_cancel₀ _ hr0.ne']
  have hle : ‖a / R‖ ≤ R := le_of_mul_le_mul_right (by rw [hu, ← sq]; exact ha) hr0
  have h2 : 1 - ‖a‖ ≤ 2 * (1 - ‖a / R‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hr1.le), sq_nonneg (1 - R)]
  have he : a - a / R = ((R : ℂ) - 1) * (a / R) := by
    rw [sub_mul, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr0.ne'), one_mul]
  have hd : ‖a - a / R‖ ≤ 1 - ‖a / R‖ := by
    rw [he, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr1)]
    nlinarith [mul_le_of_le_one_right (sub_pos.mpr hr1).le (hle.trans hr1.le)]
  exact ⟨hle.trans_lt hr1, h2, by linarith [norm_sub_le_norm_sub_add_norm_sub z a (a / R)]⟩

private lemma sum_density {s : Finset ℂ} {S : ℂ → Set ℂ} {W : ℂ → ℝ} {b : ℂ → ℝ}
    {K : ℝ} (hs : ∀ a ∈ s, IsCompact (S a)) (hsub : ∀ a ∈ s, S a ⊆ closedBall (0 : ℂ) R)
    (hc : ContinuousOn W (closedBall 0 R)) (hn : ∀ z, 0 ≤ W z) (hb : ∀ a ∈ s, 0 < b a)
    (hi : ∀ a ∈ s, ∫ z in S a, W z ≤ K * b a) :
    ∃ d : ℂ → ℝ, IntegrableOn d (closedBall 0 R) ∧ (∀ z, 0 ≤ d z) ∧
      (∫ z in closedBall (0 : ℂ) R, d z) ≤ s.card * K ∧
      ∀ a ∈ s, ∀ z ∈ S a, W z ≤ b a * d z := by
  let M := volume.restrict (closedBall (0 : ℂ) R)
  let w (a : ℂ) := (S a).indicator fun z => W z / b a
  have hint (a : ℂ) (ha : a ∈ s) : Integrable (w a) M := by
    have h := ((hc.mono (hsub a ha)).div_const (b a)).integrableOn_compact (μ := M) (hs a ha)
    exact h.integrable_indicator (hs a ha).measurableSet
  have hw (z a : ℂ) (ha : a ∈ s) : 0 ≤ w a z :=
    Set.indicator_nonneg (fun t _ => div_nonneg (hn t) (hb a ha).le) _
  refine ⟨fun z => ∑ a ∈ s, w a z, integrable_finsetSum s hint,
    fun z => Finset.sum_nonneg (hw z), ?_, ?_⟩
  · rw [integral_finsetSum s hint]
    refine (Finset.sum_le_sum (g := fun _ => K) ?_).trans_eq (by simp)
    intro a ha
    rw [show w a = _ from rfl, integral_indicator (hs a ha).measurableSet,
      Measure.restrict_restrict_of_subset (hsub a ha), integral_div]
    exact (div_le_iff₀ (hb a ha)).mpr (hi a ha)
  · intro a ha z hz
    have h := Finset.single_le_sum (hw z) ha
    rw [show w a z = W z / b a from indicator_of_mem hz _] at h
    exact (div_le_iff₀' (hb a ha)).mp h

private lemma scaled_energy_le {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (h0 : G 0 = 0) {w : ℂ} {C : ℝ} (hw : ‖w‖ ≤ R) (hr : R < 1) (hl : -Real.log (1 - R) ≤ L)
    (hE : (∫ z in closedBall (0 : ℂ) 1, ‖deriv G z‖ ^ 2) / π ≤ 2 * (G w).re + C) :
    (∫ z in closedBall (0 : ℂ) 1, ‖deriv G z‖ ^ 2) / π ≤ 4 * L + 2 * C := by
  have h := sum_re_le_dirichlet_energy hG h0 (fun _ : Unit => w)
    (fun _ => hw.trans_lt hr) (w := 0) (by simp) («p» := 1) zero_lt_one
  have hpoint : (G w).re ≤ -Real.log ‖1 - conj w * w‖ +
      ((∫ z in closedBall (0 : ℂ) 1, ‖deriv G z‖ ^ 2) / π) / 4 := by simpa [h0] using h
  have hd : 1 - R ≤ ‖1 - conj w * w‖ := by
    refine (sub_le_sub_left hw _).trans ((le_trans ?_ (norm_sub_norm_le _ _)))
    rw [norm_one, norm_mul, norm_conj]
    exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) (hw.trans hr.le)) _
  linarith only [hpoint, hE, hl, Real.log_le_log (sub_pos.mpr hr) hd]

/-- Suppose `f` is normalized univalent and `f(z) = z exp(g(z))` on the unit disk, where
`g` is holomorphic there and `g(0) = 0`. There are constants `K > 0` and `C` such that for
`1/2 ≤ R < 1`, `L ≥ 1`, and `−log(1 − R) ≤ L`, the dilation `G(z) = g(Rz)` is analytic on
a neighborhood of the closed unit disk. The integral of `‖G'‖²` over that disk divided by `π` is at
most `2 Re G(w) + C` for some `‖w‖ ≤ R`. For each natural `m`, there is a nonnegative
integrable density on the closed disk of radius `R²` with integral at most
`K L³ (m + 1)^(p - 1)`,
where `p = 573/1148`. At each point `z` there, the density times
`exp(Re G(u)) (1 - ‖u‖)^p` bounds `‖f' z‖ ‖z‖^m` from above for some `‖u‖ < 1` with
`‖z - u‖ ≤ 10 (1 - ‖u‖)`. -/
theorem exists_moment_density (hf : IsNormalizedUnivalent f)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z)) :
    ∃ K C : ℝ, 0 < K ∧ ∀ R L : ℝ, 1 / 2 ≤ R → R < 1 → 1 ≤ L → -Real.log (1 - R) ≤ L →
      AnalyticOnNhd ℂ (fun z : ℂ => g (R * z)) (closedBall 0 1) ∧
      (∃ w : ℂ, ‖w‖ ≤ R ∧ (∫ z in closedBall (0 : ℂ) 1,
        ‖deriv (fun t : ℂ => g (R * t)) z‖ ^ 2) / π ≤ 2 * (g (R * w)).re + C) ∧
      ∀ m : ℕ, ∃ d : ℂ → ℝ, IntegrableOn d (closedBall 0 (R ^ 2)) ∧ (∀ z, 0 ≤ d z) ∧
        (∫ z in closedBall (0 : ℂ) (R ^ 2), d z) ≤ K * L ^ 3 * ((m : ℝ) + 1) ^ (p - 1) ∧
        ∀ z : ℂ, ‖z‖ ≤ R ^ 2 → ∃ u : ℂ, ‖u‖ < 1 ∧ ‖z - u‖ ≤ 10 * (1 - ‖u‖) ∧
          ‖deriv f z‖ * ‖z‖ ^ m ≤ rexp (g (R * u)).re * (1 - ‖u‖) ^ p * d z := by
  obtain ⟨D, hD, hd⟩ := exists_regularPart_deriv_bound hf hg he
  obtain ⟨C, hC⟩ := exists_dilated_energy_bound hf hg hg0 he
  obtain ⟨K, hK, hk⟩ := exists_local_deriv_moment_bound
  let M := 2 * (1 + D) + rexp (D + 1)
  have hD0 : 0 < D := by linarith
  have hM : 0 < M := by unfold M; positivity
  refine ⟨(64 * (4 + 2 * |C|) + 1) * (K * M * 2 ^ p), C, by positivity, ?_⟩
  intro R L hr hr1 hL hl
  have hr0 : 0 < R := by linarith
  have hr2 : R ^ 2 < 1 := by nlinarith
  have hL0 : 0 < L := by linarith
  obtain ⟨ha, w, hw, hw'⟩ := hC R hr hr1
  refine ⟨ha, ⟨w, hw, hw'⟩, fun m => ?_⟩
  obtain ⟨s, hcard, hs, hcov⟩ := exists_log_derivative_cover hg hD0 hd hr hr1 hL0 hl
  have hcount : (s.card : ℝ) ≤ (64 * (4 + 2 * |C|) + 1) * L ^ 3 := by
    have hb := scaled_energy_le ha (by simp [hg0]) hw hr1 hl hw'
    rw [integral_norm_deriv_sq_dilate hg hr0 hr1] at hb
    have ht : 4 * L + 2 * C ≤ (4 + 2 * |C|) * L := by
      nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left hL (abs_nonneg C)]
    linarith only [hcard, mul_le_mul_of_nonneg_left (hb.trans ht)
      (show 0 ≤ 64 * L ^ 2 by positivity), show 1 ≤ L ^ 3 from one_le_pow₀ hL]
  let B := closedBall (0 : ℂ) (R ^ 2)
  let A (a : ℂ) := M * rexp (g a).re
  let S (a : ℂ) := (B ∩ (fun z => ‖f z‖) ⁻¹' Iic (A a)) ∩ closedBall a (4 * (1 - ‖a‖))
  let b (a : ℂ) := rexp (g a).re * (1 - ‖a / R‖) ^ p
  have hsub : B ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr2
  have hS (a : ℂ) (_ : a ∈ s) : IsCompact (S a) := by
    refine (isCompact_closedBall _ _).of_isClosed_subset ?_ (fun _ hz => hz.1.1)
    exact (((hf.1.continuousOn.mono hsub).norm.preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Iic).inter isClosed_closedBall)
  have hS' (a : ℂ) (_ : a ∈ s) : S a ⊆ B := fun _ hz => hz.1.1
  have hsc (a : ℂ) (ha : a ∈ s) := rescale_anchor (z := a) hr hr1 (hs a ha)
    (by rw [sub_self, norm_zero]; linarith [(hs a ha).trans_lt hr2])
  have hb (a : ℂ) (ha : a ∈ s) : 0 < b a :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (sub_pos.mpr (hsc a ha).1) _)
  let T := ((m : ℝ) + 1) ^ (p - 1)
  have ht : 0 < T := by unfold T; positivity
  have hi (a : ℂ) (ha : a ∈ s) : ∫ z in S a, ‖deriv f z‖ * ‖z‖ ^ m ≤ K * M * 2 ^ p * T * b a := by
    have h1 := (hs a ha).trans_lt hr2
    have hnorm := normalization_le hg he hd (mem_ball_zero_iff.mpr h1)
    have hA : 0 < A a := mul_pos hM (Real.exp_pos _)
    have hB : (1 - ‖a‖ ^ 2) * ‖deriv f a‖ ≤ A a := hnorm.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
    refine (hk hf h1 (hS a ha) ((hS' a ha).trans hsub)
      (fun z hz => by simpa [mem_closedBall, dist_eq_norm] using hz.2) hA hB
        (fun _ hz => hz.1.2) m).trans ?_
    have hpow := Real.rpow_le_rpow (sub_pos.mpr h1).le (hsc a ha).2.1 (by norm_num : 0 ≤ p)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr (hsc a ha).1).le] at hpow
    unfold b A T
    convert mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ K * M * rexp (g a).re * ((m : ℝ) + 1) ^ (p - 1) by positivity) using 1 <;> ring
  have hcont : ContinuousOn (fun z => ‖deriv f z‖ * ‖z‖ ^ m) B :=
    ((hf.1.deriv isOpen_ball).continuousOn.mono hsub).norm.mul (continuous_norm.continuousOn.pow m)
  obtain ⟨d, hint, hn, hsum, hdom⟩ := sum_density hS hS' hcont (fun _ => by positivity) hb hi
  refine ⟨d, hint, hn, hsum.trans ?_, ?_⟩
  · convert mul_le_mul_of_nonneg_right hcount (show 0 ≤ K * M * 2 ^ p * T by positivity)
      using 1
    unfold T
    ring
  intro z hz
  obtain ⟨a, ha, hza, hga⟩ := hcov z hz
  have hfa : ‖f z‖ ≤ A a := by
    have hz1 := hz.trans_lt hr2
    rw [he z (mem_ball_zero_iff.mpr hz1), norm_mul, norm_exp]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hz1.le).trans
      ((Real.exp_le_exp.mpr hga).trans ?_)
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le
  refine ⟨a / R, (hsc a ha).1, (rescale_anchor hr hr1 (hs a ha) hza).2.2, ?_⟩
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr0.ne')]
  exact hdom a ha z ⟨⟨mem_closedBall_zero_iff.mpr hz, hfa⟩, by
    simpa [mem_closedBall, dist_eq_norm] using hza⟩

end Complex
