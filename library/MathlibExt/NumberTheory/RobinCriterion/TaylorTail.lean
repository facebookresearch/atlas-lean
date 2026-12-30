/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.TailIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Taylor expansion of a nonnegative tail integral

Suppose `f` is measurable on ℝ, nonnegative on `(1,∞)` and absolutely integrable there against
`x^(-a)` for real `a < c`. If a holomorphic function on the disk of radius `r` centered at `c`
agrees locally at `c` with the transform, Taylor expansion gives convergence at `c-u` for
`0 < u < r`. The terms under the integral are nonnegative.
-/

namespace MetaMathlibExt.Robin

variable {f : ℝ → ℝ} {a c r : ℝ}

/-- For measurable `f`, convergence against `x^(-a)` on `(1,∞)` implies convergence
against every weight `x^(-c)` with `a ≤ c`. -/
public theorem integrable_tail_mono (hf : Measurable f)
    (hi : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1)) (hc : a ≤ c) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-c)) (Set.Ioi 1) := by
  refine MeasureTheory.Integrable.mono hi (by fun_prop) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 ≤ x := zero_le_one.trans hx.le
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le
    (neg_le_neg hc)) (norm_nonneg _)

private theorem moment_integrable (hf : Measurable f)
    (hi : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1)) (hc : a < c)
    (n : ℕ) : MeasureTheory.IntegrableOn
      (fun x => f x * (-Real.log x) ^ n * x ^ (-c)) (Set.Ioi 1) := by
  induction n generalizing c with
  | zero => simpa using integrable_tail_mono hf hi hc.le
  | succ n ih =>
    obtain ⟨b, hb, hb'⟩ := exists_between hc
    simp only [pow_succ, ← mul_assoc]
    exact integrable_tail_log (by fun_prop) (ih hb) hb'

/-- If a measurable real function is absolutely integrable against `x^(-a)` on `(1,∞)` for
real `a`, the `n`th derivative of its tail transform at `Re s > a` inserts the factor
`(-log x)^n` into the integral. -/
public theorem tailMellin_iteratedDeriv (hf : Measurable f)
    (hi : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1))
    (n : ℕ) {s : ℂ} (hs : a < s.re) :
    iteratedDeriv n (tailMellin f) s =
      tailMellin (fun x => f x * (-Real.log x) ^ n) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, hb, hb'⟩ := exists_between hs
    have he : iteratedDeriv n (tailMellin f) =ᶠ[nhds s]
        tailMellin (fun x => f x * (-Real.log x) ^ n) := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, he.deriv_eq, (hasDerivAt_tailMellin (by fun_prop)
      (moment_integrable hf hi hb n) hb').deriv]
    simp only [pow_succ, ← mul_assoc]

private theorem taylor_moment (hf : Measurable f)
    (hi : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1))
    (hc : a < c) (u : ℝ) (n : ℕ) :
    HasTailIntegral (fun x => f x * ((Real.log x * u) ^ n / n.factorial)) c
      (((n.factorial : ℂ)⁻¹ * ((↑(c - u) : ℂ) - c) ^ n *
        iteratedDeriv n (tailMellin f) c).re) := by
  rw [tailMellin_iteratedDeriv hf hi n hc, tailMellin_real]
  let g := fun x => f x * (-Real.log x) ^ n
  have h : HasTailIntegral g c (∫ x in Set.Ioi (1 : ℝ), g x * x ^ (-c)) :=
    ⟨moment_integrable hf hi hc n, rfl⟩
  refine (h.scale ((n.factorial : ℝ)⁻¹ * (-u) ^ n)).congr ?_ ?_
  · intro x _
    dsimp only [g]
    rw [show Real.log x * u = -Real.log x * -u by ring, mul_pow]
    ring
  · rw [← Complex.ofReal_re ((n.factorial : ℝ)⁻¹ * _ * _)]
    congr 1
    push_cast
    rw [sub_right_comm, sub_self, zero_sub]

/-- Suppose `f` is measurable and nonnegative for `x > 1`, with absolutely
convergent tail integral at `a < c`. If a holomorphic function on a disk
centered at real `c` agrees locally with that transform, then the real
integral converges at `c-u` for every `0 < u < r` in that disk. -/
public theorem left_of_taylor (hf : Measurable f) (hp : ∀ x, 1 < x → 0 ≤ f x)
    (hi : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1))
    (hc : a < c) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (Metric.ball (c : ℂ) r))
    (he : F =ᶠ[nhds (c : ℂ)] tailMellin f) {u : ℝ} (hu : 0 < u) (hr : u < r) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-(c - u))) (Set.Ioi 1) := by
  have hm : ((c - u : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hu]
    exact hr
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hd hm)
  have hs := HasTailIntegral.nonneg_series (taylor_moment hf hi hc u)
    (fun n x hx => by have := hp x hx; have := Real.log_pos hx; positivity)
    (a := (F (c - u : ℝ)).re) (by
      refine h.congr_fun fun n => ?_
      rw [he.iteratedDeriv_eq n]
      simp [smul_eq_mul, mul_assoc])
  refine hs.1.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx' := zero_lt_one.trans hx
  dsimp only
  rw [tsum_mul_left, ← show Real.exp (Real.log x * u) =
        ∑' n : ℕ, (Real.log x * u) ^ n / n.factorial by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
    Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hx', mul_assoc, ← Real.exp_add]
  ring_nf

end MetaMathlibExt.Robin
