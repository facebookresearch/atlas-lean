/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.BergmanPlateaux.Radial
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Area integrability of the exponential

The shell's width cancels the exponential of the height, leaving a summable bound for
the integrals of both squared moduli. No boundary value of the series is used.
-/

open MeasureTheory Metric Real Set Filter
open scoped ENNReal

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

private def layer (n : ℕ) : Set ℂ := closedBall 0 (shell (n + 1)) \ ball 0 (shell n)

private theorem cover : ball (0 : ℂ) 1 ⊆ ⋃ n, layer n := by
  intro z hz
  obtain ⟨m, hm⟩ := (shell_limit.eventually_const_lt (mem_ball_zero_iff.mp hz)).exists
  induction m with
  | zero =>
    have he : shell 0 = 0 := by norm_num [shell]
    exact ((norm_nonneg z).not_gt (hm.trans_eq he)).elim
  | succ m ih =>
    rcases lt_or_ge ‖z‖ (shell m) with ht | ht
    · exact ih ht
    exact mem_iUnion.mpr ⟨m, mem_closedBall_zero_iff.mpr hm.le,
      fun h => ht.not_gt (mem_ball_zero_iff.mp h)⟩

private theorem layer_area (n : ℕ) : volume.real (layer n) ≤ 2 * π * (1 - shell n) := by
  have hs : ball (0 : ℂ) (shell n) ⊆ closedBall 0 (shell (n + 1)) :=
    (ball_subset_ball (shell_strict.monotone (Nat.le_succ n))).trans ball_subset_closedBall
  have h := (radius_bounds (n + 1)).2
  rw [layer, measureReal_sdiff hs measurableSet_ball (measure_closedBall_lt_top.ne),
    Measure.real, Measure.real, Complex.volume_closedBall, Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (radius_bounds n).1, ENNReal.toReal_ofReal (radius_bounds (n + 1)).1,
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  have he : shell (n + 1) ^ 2 ≤ 1 := pow_le_one₀ (radius_bounds _).1 (h.1.trans h.2).le
  nlinarith [mul_le_mul_of_nonneg_right he pi_pos.le,
    mul_nonneg pi_pos.le (sq_nonneg (1 - shell n))]

private theorem cancellation (n : ℕ) :
    (2 : ℝ) ^ (4 * 16 ^ n + 4 : ℕ) * (2 * π * (1 - shell n)) ≤
      512 * π * (1 / 2 : ℝ) ^ n := by
  have h : n ≤ 48 * n ^ 2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) n; omega
  rw [shell, sub_sub_cancel, pow_add 2 (4 * 16 ^ n : ℕ) 4,
    pow_add 2 (4 * 16 ^ n : ℕ) (48 * n ^ 2)]
  refine le_trans (b := 512 * π * (1 / 2 : ℝ) ^ (48 * n ^ 2)) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
      (by positivity))
  rw [div_pow, one_pow]
  apply le_of_eq
  field_simp
  ring

private theorem shell_memLp {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 1))
    (hb : ∀ n, ∀ z ∈ layer n, ‖g z‖ ^ 2 ≤ (2 : ℝ) ^ (4 * 16 ^ n + 4 : ℕ)) :
    MemLp g 2 (volume.restrict (ball 0 1)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (hg.aestronglyMeasurable measurableSet_ball)).mpr
  have hk (n : ℕ) : IsCompact (layer n) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  refine IntegrableOn.mono_set (integrableOn_iUnion_of_summable_integral_norm
    (s := layer) (f := fun z => ‖g z‖ ^ 2) ?_ ?_) cover
  · intro n
    have h := (radius_bounds (n + 1)).2
    have hs : layer n ⊆ ball (0 : ℂ) 1 := fun _ hz =>
      closedBall_subset_ball (h.1.trans h.2) hz.1
    exact ((hg.mono hs).norm.pow 2).integrableOn_compact (hk n)
  · refine Summable.of_norm_bounded (summable_geometric_two.mul_left (512 * π)) ?_
    intro n
    refine (norm_setIntegral_le_of_norm_le_const (hk n).measure_lt_top
      (C := (2 : ℝ) ^ (4 * 16 ^ n + 4 : ℕ)) ?_).trans ?_
    · intro z hz
      simpa using hb n z hz
    exact (mul_le_mul_of_nonneg_left (layer_area n) (by positivity)).trans (cancellation n)

private def scaledExp (H : ℂ → ℂ) (z : ℂ) : ℂ := Complex.exp (↑(2 * log 2 : ℝ) * H z)

private theorem scaled_mem {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H (ball 0 1))
    (hb : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ shell (n + 1) → |(H z).re| ≤ (16 : ℝ) ^ n + 1) :
    DifferentiableOn ℂ (scaledExp H) (ball 0 1) ∧
      MemLp (scaledExp H) 2 (volume.restrict (ball 0 1)) := by
  have he : DifferentiableOn ℂ (scaledExp H) (ball 0 1) :=
    (hd.const_mul (↑(2 * log 2 : ℝ) : ℂ)).cexp
  refine ⟨he, shell_memLp he.continuousOn ?_⟩
  intro n z hz
  have hr := (abs_le.mp (hb n z (mem_closedBall_zero_iff.mp hz.1))).2
  have ht (k : ℕ) : (2 : ℝ) ^ k = exp (k * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [scaledExp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sq, ← exp_add, ht, exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hr (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

/-- There are a continuous weight, positive at one and between zero and one half on the
unit circle, and a nowhere-zero function `f` equal to one at zero. Both `f` and its
pointwise reciprocal are holomorphic and square integrable on the unit disc. At each
positive stage, `‖f‖` reaches at least the exponential of the log threshold on every unit
direction whose carrier power has positive weight, evaluated at the testing radius. -/
public theorem invertible_plateaux :
    ∃ (u : ℂ → ℝ) (f : ℂ → ℂ), Continuous u ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ u z ∧ u z ≤ 1 / 2) ∧ 0 < u 1 ∧ f 0 = 1 ∧ (∀ z, f z ≠ 0) ∧
      (DifferentiableOn ℂ f (ball 0 1) ∧ MemLp f 2 (volume.restrict (ball 0 1))) ∧
      (DifferentiableOn ℂ (fun z => (f z)⁻¹) (ball 0 1) ∧
        MemLp (fun z => (f z)⁻¹) 2 (volume.restrict (ball 0 1))) ∧
      ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = 1 → 0 < u (z ^ (2 * low (n + 1))) →
        exp (level (n + 1)) ≤ ‖f (radius (n + 1) * z)‖ := by
  obtain ⟨u, H, hc, hw, hu, hd, h₀, hb, hp⟩ := analytic_plateaux
  refine ⟨u, scaledExp H, hc, hw, hu, by simp [scaledExp, h₀], fun z => Complex.exp_ne_zero _,
    scaled_mem hd hb, ?_, ?_⟩
  · have he : (fun z => (scaledExp H z)⁻¹) = scaledExp (-H) := by
      ext z
      simp [scaledExp, Complex.exp_neg]
    rw [he]
    exact scaled_mem hd.neg fun n z hz => by simpa using hb n z hz
  · intro n z hz ht
    rw [scaledExp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, exp_le_exp, level]
    exact mul_le_mul_of_nonneg_left (hp n z hz ht)
      (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))

end MathlibExt.Analysis.BergmanPlateaux
