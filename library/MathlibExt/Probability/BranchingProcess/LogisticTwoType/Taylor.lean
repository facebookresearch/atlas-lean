/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Second-order increments along a fixed direction

Divide the error after the linear term by the squared step size. At step size zero use
half the second directional derivative. Local twice continuous differentiability gives
continuity of this quotient at zero as the base point varies. For bounded functions it
also yields a bound uniform in all step sizes near the given base point.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

variable {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- The coefficient of the squared step after subtracting the linear term in direction `v`.
At zero step it is defined to be half the iterated line derivative. -/
def quadraticCoeff (f : ℝ × ℝ → ℝ) (v x : ℝ × ℝ) (h : ℝ) : ℝ :=
  if h = 0 then lineDeriv ℝ (fun y => lineDeriv ℝ f y v) x v / 2
  else (f (x + h • v) - f x - h * lineDeriv ℝ f x v) / h ^ 2

/-- For any real function `f` on `ℝ × ℝ`, point `x`, direction `v`, and real step `h`, the
increment from `x` to `x + h • v` equals `h` times the line derivative at `x` along `v` plus
`h²` times `quadraticCoeff f v x h`. -/
lemma jump_expansion (f : ℝ × ℝ → ℝ) (v x : ℝ × ℝ) (h : ℝ) :
    f (x + h • v) - f x =
      h * lineDeriv ℝ f x v + h ^ 2 * quadraticCoeff f v x h := by
  by_cases hh : h = 0
  · simp [hh]
  rw [quadraticCoeff, ite_eq_right hh, mul_div_cancel₀ _ (pow_ne_zero 2 hh)]
  ring

private lemma smooth_lineDeriv {k : ℕ} (hf : ContDiffAt ℝ ((k : WithTop ℕ∞) + 1) f x)
    (v : ℝ × ℝ) : ContDiffAt ℝ k (fun y => lineDeriv ℝ f y v) x := by
  refine ((hf.fderiv_right le_rfl).clm_apply
    (contDiffAt_const (c := v))).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by simp)] with y hy
  exact (hy.differentiableAt (by simp)).lineDeriv_eq_fderiv

/-- If `f : ℝ × ℝ → ℝ` is `C²` at `x`, then for any fixed direction `v` its line derivative
along `v` is `C¹` at `x`. -/
lemma smooth_first (hf : ContDiffAt ℝ 2 f x) (v : ℝ × ℝ) :
    ContDiffAt ℝ 1 (fun y => lineDeriv ℝ f y v) x :=
  smooth_lineDeriv (k := 1) (by simpa only [Nat.cast_one, one_add_one_eq_two] using hf) v

private lemma continuous_second (hf : ContDiffAt ℝ 2 f x) (v : ℝ × ℝ) :
    ContinuousAt (fun z => lineDeriv ℝ (fun y => lineDeriv ℝ f y v) z v) x :=
  (smooth_lineDeriv (k := 0) (by simpa using smooth_first hf v) v).continuousAt

private lemma deriv_along {v x : ℝ × ℝ} {t h : ℝ}
    (hf : DifferentiableAt ℝ f (x + (t * h) • v)) :
    HasDerivAt (fun u : ℝ => f (x + (u * h) • v))
      (h * lineDeriv ℝ f (x + (t * h) • v) v) t := by
  have hd := (((hasDerivAt_id' t).mul_const h).smul_const v).const_add x
  simpa only [Function.comp_def, one_mul, hf.lineDeriv_eq_fderiv, map_smul, smul_eq_mul]
    using hf.hasFDerivAt.comp_hasDerivAt t hd

private lemma second_point {v : ℝ × ℝ} {h : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + (t * h) • v)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, quadraticCoeff f v x h =
      lineDeriv ℝ (fun y => lineDeriv ℝ f y v) (x + (t * h) • v) v / 2 := by
  by_cases hh : h = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [quadraticCoeff, hh]⟩
  let z (t : ℝ) := x + (t * h) • v
  let D (y : ℝ × ℝ) := lineDeriv ℝ f y v
  let Φ (t : ℝ) := f (z t) + (1 - t) * h * D (z t)
  have dΦ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt Φ ((1 - t) * h ^ 2 * lineDeriv ℝ D (z t) v) t := by
    have df := deriv_along ((hf t ht).differentiableAt (by norm_num))
    have dd := deriv_along ((smooth_first (hf t ht) v).differentiableAt (by norm_num))
    have dt := ((hasDerivAt_id' t).const_sub 1).mul_const h
    convert df.add (dt.mul dd) using 1
    dsimp only [D, z]
    ring
  have dg (t : ℝ) : HasDerivAt (fun u : ℝ => 2 * u - u ^ 2) (2 * (1 - t)) t := by
    convert ((hasDerivAt_id' t).const_mul 2).sub (hasDerivAt_pow 2 t) using 1
    norm_num
    ring
  obtain ⟨t, ht, hEq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope Φ
    (fun t => (1 - t) * h ^ 2 * lineDeriv ℝ D (z t) v) zero_lt_one
    (fun t ht => (dΦ t ht).continuousAt.continuousWithinAt)
    (fun t ht => dΦ t (Set.Ioo_subset_Icc_self ht)) (fun u => 2 * u - u ^ 2)
    (fun t => 2 * (1 - t)) (by fun_prop) (fun t _ => dg t)
  refine ⟨t, Set.Ioo_subset_Icc_self ht, ?_⟩
  simp only [Φ, z, one_mul, zero_mul, zero_smul, add_zero, sub_self, mul_zero, sub_zero,
    one_pow, zero_pow two_ne_zero, mul_one] at hEq
  rw [quadraticCoeff, ite_eq_right hh, div_eq_div_iff (pow_ne_zero 2 hh) (by norm_num)]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht.2.ne')
  dsimp [D] at *
  linear_combination -hEq

/-- For `f` twice continuously differentiable at `x` and fixed direction `v`, the quadratic
coefficient tends to half the second line derivative as the base point tends to `x` and
the step size tends to zero. -/
lemma tendsto_quadraticCoeff (hf : ContDiffAt ℝ 2 f x) (v : ℝ × ℝ) :
    Tendsto (fun p : (ℝ × ℝ) × ℝ => quadraticCoeff f v p.1 p.2) (𝓝 (x, 0))
      (𝓝 (lineDeriv ℝ (fun y => lineDeriv ℝ f y v) x v / 2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc := (continuous_second hf v).tendsto.div_const (2 : ℝ)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by norm_num)).and ((Metric.tendsto_nhds.mp hc) ε hε))
  have hu : Tendsto (fun p : (ℝ × ℝ) × ℝ => ‖p.1 - x‖ + |p.2| * ‖v‖)
      (𝓝 (x, 0)) (𝓝 0) := by
    simpa using (show Continuous fun p : (ℝ × ℝ) × ℝ => ‖p.1 - x‖ + |p.2| * ‖v‖
      by fun_prop).tendsto (x, 0)
  filter_upwards [hu.eventually (gt_mem_nhds hδ)] with p hp
  have he (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dist (p.1 + (t * p.2) • v) x < δ := by
    rw [dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hp)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  obtain ⟨t, ht, heq⟩ := second_point fun t ht => (hd (he t ht)).1
  rw [heq]
  exact (hd (he t ht)).2

/-- For a bounded function twice continuously differentiable at `x`, and a fixed direction
`v`, one bound holds for the quadratic coefficients at all sufficiently near base points and
all real steps, including those leaving the differentiability neighborhood. -/
lemma bounded_quadraticCoeff (hf : ContDiffAt ℝ 2 f x) (v : ℝ × ℝ)
    {B : ℝ} (hb : ∀ y, |f y| ≤ B) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ h, |quadraticCoeff f v y h| ≤ C := by
  let M := |lineDeriv ℝ (fun y => lineDeriv ℝ f y v) x v / 2| + 1
  let D := |lineDeriv ℝ f x v| + 1
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_quadraticCoeff hf v).abs.eventually
      (gt_mem_nhds (show _ < M from lt_add_one _)))
  have hd' := (smooth_first hf v).continuousAt.tendsto.abs.eventually
    (gt_mem_nhds (show _ < D from lt_add_one _))
  refine ⟨max M (2 * B / δ ^ 2 + D / δ), ?_⟩
  filter_upwards [hd', Metric.ball_mem_nhds x hδ] with y hy hy'
  intro h
  rcases lt_or_ge |h| δ with hh | hh
  · refine le_max_of_le_left (le_of_lt (hd (y := (y, h)) ?_))
    simpa [Prod.dist_eq, max_lt_iff, Real.dist_eq] using
      (show dist y x < δ ∧ |h| < δ from ⟨hy', hh⟩)
  have hh' : 0 < |h| := hδ.trans_le hh
  have hB := (abs_nonneg _).trans (hb x)
  have hD : 0 ≤ D := by unfold D; positivity
  refine le_max_of_le_right ?_
  rw [quadraticCoeff, ite_eq_right (abs_pos.mp hh'), abs_div, abs_pow]
  calc
    _ ≤ (2 * B + |h| * D) / |h| ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans (two_mul B).symm.le)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hy.le hh'.le
    _ = 2 * B / |h| ^ 2 + D / |h| := by field_simp
    _ ≤ _ := by gcongr

end

end MathlibExt.Probability.LogisticBranching
