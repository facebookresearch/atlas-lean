/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Poisson
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-!
# Propagation of a lower bound over a full period

Suppose a strip weight is positive at heights `y ≥ Y ≥ 1` and its logarithmic
Laplacian there is at most `K/y²` with `K ≥ 0`. Subtracting `K log y` from
the negative logarithm gives a subharmonic function for `y > Y`. At heights
`y > Y + 2`, Poisson comparison on disks of radius two propagates the bound
from one point on a horizontal line to the entire line.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "lap" => Laplacian.laplacian

variable {f : ℂ → ℝ} {Y K : ℝ}

private theorem compare_horizontal (hf : StripWeight f) (hY : 1 ≤ Y)
    (hp : ∀ t : ℂ, Y ≤ t.im → 0 < f t) (hk : 0 ≤ K)
    (hl : ∀ t : ℂ, Y ≤ t.im → lap (Real.log ∘ f) t ≤ K / t.im ^ 2)
    {z c : ℂ} (hz : Y + 2 < z.im) (hc : c.im = z.im) :
    -Real.log (f z) ≤ -4 * Real.log (f c) + K * z.im := by
  let S := {t : ℂ | Y < t.im}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  let u := Real.log ∘ f
  let g := fun t : ℂ => Real.log t.im
  let v := -u - K • g
  have h (t : ℂ) (ht : t ∈ S) : ContDiffAt ℝ 2 u t ∧ 0 < lap u t :=
    hf.strict t (hY.trans ht.le) (hp t ht.le)
  have hg (t : ℂ) (ht : t ∈ S) : ContDiffAt ℝ 2 g t := by
    have ht' : 0 < t.im := zero_lt_one.trans_le (hY.trans ht.le)
    exact Complex.imCLM.contDiff.contDiffAt.log ht'.ne'
  have hu : Complex.IsContinuousSubharmonicOn u S :=
    subharmonic_of_laplacian ho (fun t ht => (h t ht).1) fun t ht => (h t ht).2.le
  have d (t) (ht : t ∈ S) : ContDiffAt ℝ 2 (-u) t := (h t ht).1.neg
  have e (t) (ht : t ∈ S) : ContDiffAt ℝ 2 (K • g) t := (hg t ht).const_smul K
  have hv : Complex.IsContinuousSubharmonicOn v S := by
    apply subharmonic_of_laplacian ho (fun t ht => (d t ht).sub (e t ht))
    intro t ht
    have ht' := zero_lt_one.trans_le (hY.trans ht.le)
    have eq : lap g t = -1 / t.im ^ 2 := laplacian_log_height ht'
    change 0 ≤ lap (-u - K • g) t
    rw [(d t ht).laplacian_sub (e t ht), InnerProductSpace.laplacian_neg,
      InnerProductSpace.laplacian_smul K (hg t ht), eq, smul_eq_mul, Pi.neg_apply,
      ← mul_div_assoc, mul_neg_one, neg_div, sub_neg_eq_add, neg_add_eq_sub]
    exact sub_nonneg.mpr (hl t ht.le)
  have hs : Metric.closedBall c 2 ⊆ S := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    have h₀ := (abs_le.mp ((Complex.abs_im_le_norm (t - c)).trans ht)).1
    rw [Complex.sub_im] at h₀
    change Y < t.im
    linarith
  have hb (t) (ht : t ∈ Metric.sphere c 2) : v t ≤ -u t ∧ u t ≤ 0 := by
    have h₁ : Y ≤ t.im := (show Y < t.im from hs (Metric.sphere_subset_closedBall ht)).le
    exact ⟨sub_le_self _ (mul_nonneg hk (Real.log_nonneg (hY.trans h₁))),
      Real.log_nonpos (hp t h₁).le (hf.range t (hY.trans h₁)).2⟩
  let n := ⌊(z - c).re⌋
  have hnear : ‖(z - (n : ℂ)) - c‖ ≤ 1 := by
    rw [sub_right_comm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have h' : ((z - c) - (n : ℂ)).re ∈ Set.Icc (0 : ℝ) 1 := (reduce_strip _).1
    rw [abs_of_nonneg h'.1, Complex.sub_im, Complex.intCast_im, Complex.sub_im, hc,
      sub_self, sub_zero, abs_zero, add_zero]
    exact h'.2
  have hh := poisson_comparison hu hv hs hb hnear
  change -Real.log (f (z - n)) - K * Real.log (z - (n : ℂ)).im ≤ -4 * Real.log (f c) at hh
  rw [periodic_shift hf.periodic, Complex.sub_im, Complex.intCast_im, sub_zero] at hh
  have hle := Real.log_le_sub_one_of_pos (show 0 < z.im by linarith)
  linarith only [hh, mul_le_mul_of_nonneg_left (hle.trans (sub_le_self _ zero_le_one)) hk]

/-- Suppose a strip weight is positive for `y ≥ Y ≥ 1` and its logarithmic Laplacian there is
at most `K/y²` with `K ≥ 0`. Its negative logarithm is bounded above by a fixed positive
multiple of height for `y > Y + 2`. -/
theorem StripWeight.linear_bound (hf : StripWeight f) (hY : 1 ≤ Y)
    (hp : ∀ t : ℂ, Y ≤ t.im → 0 < f t) (hk : 0 ≤ K)
    (hl : ∀ t : ℂ, Y ≤ t.im → lap (Real.log ∘ f) t ≤ K / t.im ^ 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, Y + 2 < z.im → -Real.log (f z) ≤ M * z.im := by
  let a := ((Y + 1 : ℝ) : ℂ) * Complex.I
  have ha : a.im = Y + 1 := by simp [a]
  have ha' : 1 < a.im := by linarith
  have hpa := hp a (by linarith)
  let b := (Real.log (f a) - 1) / (a.im - 1)
  have hb : b < 0 := div_neg_of_neg_of_pos
    (by linarith [Real.log_nonpos hpa.le (hf.range a ha'.le).2]) (sub_pos.mpr ha')
  have he : Real.exp (b * (a.im - 1)) < f a := by
    rw [← Real.lt_log_iff_exp_lt hpa]
    unfold b
    rw [div_mul_cancel₀ _ (sub_pos.mpr ha').ne']
    linarith
  refine ⟨K - 4 * b, by linarith, fun z hz => ?_⟩
  obtain ⟨c, hc, h⟩ := strip_growth hf.periodic hf.continuous hf.strict
    (fun t ht => (hf.range t ht.ge).2) ha' he (show a.im < z.im by linarith)
  have h' := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h)).mpr h
  linarith only [compare_horizontal hf hY hp hk hl hz hc, h', hb]

/-- Suppose a strip weight is positive for `y ≥ Y ≥ 1` and its logarithmic Laplacian there is
at most `K/y²` with `K ≥ 0`. For `y > Y + 2` it dominates an even power of the norm of the
period-one exponential coordinate. -/
theorem StripWeight.power_bound (hf : StripWeight f) (hY : 1 ≤ Y)
    (hp : ∀ t : ℂ, Y ≤ t.im → 0 < f t) (hk : 0 ≤ K)
    (hl : ∀ t : ℂ, Y ≤ t.im → lap (Real.log ∘ f) t ≤ K / t.im ^ 2) :
    ∃ n : ℕ, ∀ z : ℂ, Y + 2 < z.im → ‖Function.Periodic.qParam 1 z ^ n‖ ^ 2 ≤ f z := by
  obtain ⟨M, _, hm⟩ := hf.linear_bound hY hp hk hl
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (4 * Real.pi))
  have h' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hn
  refine ⟨n, fun z hz => ?_⟩
  rw [norm_pow, Function.Periodic.norm_qParam, div_one, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (hp z (by linarith))]
  push_cast
  linarith only [hm z hz, mul_le_mul_of_nonneg_right h'.le (show 0 ≤ z.im by linarith)]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
