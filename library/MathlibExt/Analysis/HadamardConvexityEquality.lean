/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.Analysis.Complex.Wiman

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equality in Hadamard convexity

This module defines the logarithmic maximum modulus, its second derivative,
the one-sided differentiability and zero-limit conditions, and proves their
existential statement. The witness is `(1 - z) * exp (5 * z - z ^ 2 / 2)` at
radius `2`. For radii greater than `1`, its maximum modulus is computed by
optimizing the real part of the point on the circle. The resulting formula is
smooth in logarithmic radius, with second derivative zero at `log 2`.
Transcendence follows from a degree contradiction in a polynomial differential equation.

Sources: Hayman and Lingham, Research Problems in Function Theory,
arXiv:1809.07200, Problem 2.18 and Update 2.18,
https://arxiv.org/html/1809.07200; R. R. London,
A note on Hadamard's three circles theorem, Bull. London Math. Soc. 9 (1977),
no. 2, 182-185, https://doi.org/10.1112/blms/9.2.182.
-/

@[expose] public section

namespace MathlibExt.Analysis.HadamardConvexityEqualityWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-2018`), CC BY 4.0 (Problem 2.18). -/

/-- Log maximum modulus L(s) = log M(e^s, f). -/
noncomputable def logMaxModulus (f : ℂ → ℂ) (s : ℝ) : ℝ :=
  Real.log (Complex.wimanMaximumModulus f (Real.exp s))

/-- b(r) = (d/d log r)² log M(r,f): the second derivative of
`logMaxModulus f` at `log r`. -/
noncomputable def hadamardB (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  deriv (deriv (logMaxModulus f)) (Real.log r)

/-- The first and second derivatives genuinely exist on a punctured
right neighborhood of `log r` (excluding totalized junk zeros). -/
def EventuallyDifferentiableRight (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ᶠ s in nhdsWithin (Real.log r) (Set.Ioi (Real.log r)),
    DifferentiableAt ℝ (logMaxModulus f) s ∧
      DifferentiableAt ℝ (deriv (logMaxModulus f)) s

/-- The first and second derivatives genuinely exist on a punctured
left neighborhood of `log r`. -/
def EventuallyDifferentiableLeft (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ᶠ s in nhdsWithin (Real.log r) (Set.Iio (Real.log r)),
    DifferentiableAt ℝ (logMaxModulus f) s ∧
      DifferentiableAt ℝ (deriv (logMaxModulus f)) s

/-- b(r+0) = 0: the second-derivative function tends to 0 as the
radius approaches r from the right. -/
def rightLimitZero (f : ℂ → ℂ) (r : ℝ) : Prop :=
  Filter.Tendsto (hadamardB f)
    (nhdsWithin r (Set.Ioi r)) (nhds 0)

/-- b(r-0) = 0: the second-derivative function tends to 0 as the
radius approaches r from the left. -/
def leftLimitZero (f : ℂ → ℂ) (r : ℝ) : Prop :=
  Filter.Tendsto (hadamardB f)
    (nhdsWithin r (Set.Iio r)) (nhds 0)

/-- [AMR-022-2018] Some transcendental entire function attains two-sided
zero slope: both one-sided limits of b exist and equal 0, with genuine
differentiability on both punctured sides. -/
def conjecture : Prop :=
  ∃ f : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧ Differentiable ℂ f ∧
    Complex.IsTranscendental f ∧
    EventuallyDifferentiableRight f r ∧ EventuallyDifferentiableLeft f r ∧
    rightLimitZero f r ∧ leftLimitZero f r

open Set Filter
open scoped ContDiff

noncomputable section

private def candidate (z : ℂ) : ℂ := (1 - z) * Complex.exp (5 * z - z ^ 2 / 2)

private theorem candidate_entire : Differentiable ℂ candidate := by
  unfold candidate
  fun_prop

private theorem candidate_deriv (z : ℂ) :
    HasDerivAt candidate (((1 - z) * (5 - z) - 1) *
      Complex.exp (5 * z - z ^ 2 / 2)) z := by
  have hg : HasDerivAt (fun z : ℂ => 5 * z - z ^ 2 / 2) (5 - z) z := by
    convert ((hasDerivAt_id z).const_mul 5).sub (((hasDerivAt_id z).pow 2).div_const 2) using 1
    · ext w; simp
    · simp
  convert ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).mul hg.cexp using 1
  · ext w; simp [candidate]
  · simp; ring

private def q (r : ℝ) : ℝ := (r ^ 2 - 4 + Real.sqrt ((r ^ 2 - 4) ^ 2 + 4)) / 2

private def t (r : ℝ) : ℝ := (1 + r ^ 2 - q r) / 2

private def A (r : ℝ) : ℝ := Real.log (q r) / 2 + 5 * t r - (t r) ^ 2 + r ^ 2 / 2

private theorem q_pos (r : ℝ) : 0 < q r := by
  have hs := Real.sq_sqrt (show 0 ≤ (r ^ 2 - 4) ^ 2 + 4 by positivity)
  have hn := Real.sqrt_nonneg ((r ^ 2 - 4) ^ 2 + 4)
  have h : |r ^ 2 - 4| < Real.sqrt ((r ^ 2 - 4) ^ 2 + 4) := by
    apply (sq_lt_sq₀ (abs_nonneg _) hn).mp
    rw [sq_abs, hs]
    linarith
  unfold q
  have := neg_abs_le (r ^ 2 - 4)
  linarith

private theorem q_eq (r : ℝ) : q r * (q r + 4 - r ^ 2) = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ (r ^ 2 - 4) ^ 2 + 4 by positivity)
  unfold q
  nlinarith

private theorem qt_eq (r : ℝ) : q r * (5 - 2 * t r) = 1 := by
  unfold t
  convert q_eq r using 1; ring

private theorem t_bounds (r : ℝ) (hr : 1 / 2 ≤ r) : -r ≤ t r ∧ t r ≤ r := by
  have hq := q_pos r
  have he := q_eq r
  have hfactor : (r - 1) ^ 2 * ((r - 1) ^ 2 + 4 - r ^ 2) ≤ 1 := by
    have hm : 0 ≤ (r - 2) ^ 2 * (2 * r - 1) := by
      exact mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have hlow : (r - 1) ^ 2 ≤ q r := by
    by_contra h
    have hh : q r < (r - 1) ^ 2 := lt_of_not_ge h
    have hc : 0 < q r + 4 - r ^ 2 := by nlinarith
    have hm := mul_pos (sub_pos.mpr hh) (show 0 < (r - 1) ^ 2 + q r + 4 - r ^ 2 by nlinarith)
    nlinarith
  have hhigh : q r ≤ (r + 1) ^ 2 := by
    by_contra h
    have hh : (r + 1) ^ 2 < q r := lt_of_not_ge h
    nlinarith [sq_nonneg r]
  unfold t
  constructor <;> nlinarith

private theorem q_smooth : ContDiff ℝ ∞ q := by
  have hv : ContDiff ℝ ∞ (fun r : ℝ => (r ^ 2 - 4) ^ 2 + 4) := by fun_prop
  have hs := hv.sqrt (by intro r; positivity)
  unfold q
  fun_prop

private theorem t_smooth : ContDiff ℝ ∞ t := by
  have hq := q_smooth
  unfold t
  fun_prop

private theorem A_smooth : ContDiff ℝ ∞ A := by
  have hq := q_smooth
  have ht := t_smooth
  have hl := hq.log (fun r => (q_pos r).ne')
  unfold A
  fun_prop

private theorem candidate_transcendental : Complex.IsTranscendental candidate := by
  rintro ⟨p, hp⟩
  have hp0 : p ≠ 0 := by
    intro h
    have := hp 0
    simp [h, candidate] at this
  have hpoly : (1 - Polynomial.X) * p.derivative =
      (Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X + Polynomial.C 4) * p := by
    apply Polynomial.funext
    intro z
    have hd := (candidate_deriv z).deriv
    have hf : candidate = fun z => p.eval z := funext hp
    rw [hf, Polynomial.deriv] at hd
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
    rw [← hp z, hd]
    unfold candidate
    ring
  have h2 : (Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X +
      Polynomial.C 4 : Polynomial ℂ).natDegree = 2 := by compute_degree <;> norm_num
  have hne : (Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X +
      Polynomial.C 4 : Polynomial ℂ) ≠ 0 := by
    intro h
    simp [h] at h2
  have hb := Polynomial.natDegree_mul_le (p := (1 - Polynomial.X : Polynomial ℂ))
    (q := p.derivative)
  have h1 : (1 - Polynomial.X : Polynomial ℂ).natDegree = 1 := by compute_degree; norm_num
  have hd := Polynomial.natDegree_derivative_le p
  have he := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul hne hp0, h2] at he
  rw [he, h1] at hb
  omega

private theorem norm_candidate (r : ℝ) (z : ℂ) (hz : ‖z‖ = r) :
    ‖candidate z‖ = Real.sqrt (1 + r ^ 2 - 2 * z.re) *
      Real.exp (5 * z.re - z.re ^ 2 + r ^ 2 / 2) := by
  have hn := Complex.normSq_eq_norm_sq z
  rw [hz] at hn
  simp only [Complex.normSq_apply] at hn
  have hn1 : Complex.normSq (1 - z) = 1 + r ^ 2 - 2 * z.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im]
    nlinarith
  have he : (5 * z - z ^ 2 / 2).re = 5 * z.re - z.re ^ 2 + r ^ 2 / 2 := by
    simp [pow_two, Complex.mul_re]
    nlinarith
  rw [candidate, norm_mul, Complex.norm_exp, he, Complex.norm_def, hn1]

private theorem norm_candidate_exp (r : ℝ) (z : ℂ) (hz : ‖z‖ = r)
    (hpos : 0 < 1 + r ^ 2 - 2 * z.re) :
    ‖candidate z‖ = Real.exp (Real.log (1 + r ^ 2 - 2 * z.re) / 2 +
      5 * z.re - z.re ^ 2 + r ^ 2 / 2) := by
  rw [norm_candidate r z hz, ← Real.exp_log (Real.sqrt_pos.mpr hpos),
    Real.log_sqrt hpos.le, ← Real.exp_add]
  congr 1
  ring

private theorem norm_candidate_le (r : ℝ) (z : ℂ) (hz : ‖z‖ = r) :
    ‖candidate z‖ ≤ Real.exp (A r) := by
  by_cases hpos : 0 < 1 + r ^ 2 - 2 * z.re
  swap
  · rw [norm_candidate r z hz, Real.sqrt_eq_zero'.mpr (not_lt.mp hpos), zero_mul]
    exact (Real.exp_pos _).le
  have hq := q_pos r
  have ht : 5 - 2 * t r = 1 / q r := by
    apply (eq_div_iff hq.ne').mpr
    simpa [mul_comm] using qt_eq r
  have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hq)
  rw [Real.log_div hpos.ne' hq.ne'] at hlog
  have hquot : (1 + r ^ 2 - 2 * z.re) / q r - 1 =
      -2 * (z.re - t r) / q r := by
    field_simp
    unfold t
    ring
  rw [hquot] at hlog
  have he : 5 * z.re - z.re ^ 2 - (5 * t r - t r ^ 2) =
      (5 - 2 * t r) * (z.re - t r) - (z.re - t r) ^ 2 := by ring
  rw [ht] at he
  simp only [div_eq_mul_inv, one_mul] at hlog he
  rw [norm_candidate_exp r z hz hpos]
  apply Real.exp_le_exp.mpr
  unfold A
  nlinarith [sq_nonneg (z.re - t r)]

private theorem maximum_candidate (r₀ : ℝ) (hr₀ : 1 / 2 ≤ |r₀|) :
    Complex.wimanMaximumModulus candidate r₀ = Real.exp (A r₀) := by
  have hA : A r₀ = A |r₀| := by simp only [A, t, q, sq_abs]
  rw [← Complex.wimanMaximumModulus_abs, hA]
  generalize |r₀| = r at hr₀ ⊢
  have hr := hr₀
  obtain ⟨htlow, hthigh⟩ := t_bounds r hr
  have hdiff : 0 ≤ r ^ 2 - t r ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hthigh) (by linarith : 0 ≤ r + t r)]
  let z : ℂ := ⟨t r, Real.sqrt (r ^ 2 - t r ^ 2)⟩
  have hz : ‖z‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg z) (by linarith)).mp
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, z]
    nlinarith [Real.sq_sqrt hdiff]
  have hnorm : ‖candidate z‖ = Real.exp (A r) := by
    have he : 1 + r ^ 2 - 2 * t r = q r := by unfold t; ring
    rw [norm_candidate_exp r z hz (by change 0 < 1 + r ^ 2 - 2 * t r; rw [he]; exact q_pos r)]
    change Real.exp (Real.log (1 + r ^ 2 - 2 * t r) / 2 +
      5 * t r - t r ^ 2 + r ^ 2 / 2) = Real.exp (A r)
    rw [he]
    rfl
  have hzs : z ∈ Metric.sphere (0 : ℂ) r := by simpa [Metric.mem_sphere] using hz
  apply le_antisymm
  · unfold Complex.wimanMaximumModulus
    rw [abs_of_pos (by linarith : 0 < r)]
    have hne : ((fun z : ℂ => ‖candidate z‖) '' Metric.sphere 0 r).Nonempty :=
      ⟨‖candidate z‖, ⟨z, hzs, rfl⟩⟩
    apply csSup_le hne
    rintro b ⟨w, hw, rfl⟩
    exact norm_candidate_le r w (by simpa [Metric.mem_sphere] using hw)
  · rw [← hnorm]
    exact Complex.norm_le_wimanMaximumModulus candidate_entire.continuous hz

private def qDerivative (r : ℝ) : ℝ :=
  r + r * (r ^ 2 - 4) / Real.sqrt ((r ^ 2 - 4) ^ 2 + 4)

private theorem q_hasDerivAt (r : ℝ) : HasDerivAt q (qDerivative r) r := by
  have hv : HasDerivAt (fun r : ℝ => r ^ 2 - 4) (2 * r) r := by
    convert ((hasDerivAt_id r).pow 2).sub_const 4 using 1 <;> simp
  have hs := ((hv.pow 2).add_const 4).sqrt (by simp only [Pi.pow_apply]; positivity)
  convert (hv.add hs).div_const 2 using 1
  · rfl
  · unfold qDerivative
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp

private def D (r : ℝ) : ℝ := r + r / q r

private theorem A_hasDerivAt (r : ℝ) : HasDerivAt A (D r) r := by
  have hq := q_hasDerivAt r
  have ht : HasDerivAt t (r - qDerivative r / 2) r := by
    convert ((((hasDerivAt_id r).pow 2).const_add 1).sub hq).div_const 2 using 1
    · rfl
    · simp; ring
  have h := ((((hq.log (q_pos r).ne').div_const 2).add (ht.const_mul 5)).sub
    (ht.pow 2)).add (((hasDerivAt_id r).pow 2).div_const 2)
  convert h using 1
  · rfl
  · unfold D
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one]
    have hq0 := (q_pos r).ne'
    have hstat := qt_eq r
    have hm := congrArg (fun x : ℝ => (2 * r - qDerivative r) * x) hstat
    field_simp
    nlinarith [hm]

private theorem q_two : q 2 = 1 := by
  have hs := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num at hs
  norm_num [q, hs]

private theorem qDerivative_two : qDerivative 2 = 2 := by norm_num [qDerivative]

private theorem D_two : D 2 = 4 := by norm_num [D, q_two]

private theorem D_hasDerivAt_two : HasDerivAt D (-2) 2 := by
  have hq : HasDerivAt q 2 2 := by simpa [qDerivative_two] using q_hasDerivAt 2
  convert (hasDerivAt_id (2 : ℝ)).add ((hasDerivAt_id (2 : ℝ)).div hq (q_pos 2).ne') using 1
  · rfl
  · simp [q_two]
    norm_num

private def L (s : ℝ) : ℝ := A (Real.exp s)

private def LD (s : ℝ) : ℝ := D (Real.exp s) * Real.exp s

private theorem L_hasDerivAt (s : ℝ) : HasDerivAt L (LD s) s :=
  (A_hasDerivAt (Real.exp s)).comp s (Real.hasDerivAt_exp s)

private theorem deriv_L : deriv L = LD := funext fun s => (L_hasDerivAt s).deriv

private theorem LD_hasDerivAt_log_two : HasDerivAt LD 0 (Real.log 2) := by
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hs : HasDerivAt Real.exp 2 (Real.log 2) := by
    simpa [hexp] using Real.hasDerivAt_exp (Real.log 2)
  have hd : HasDerivAt D (-2) (Real.exp (Real.log 2)) := by
    rw [hexp]
    exact D_hasDerivAt_two
  convert (hd.comp (Real.log 2) hs).mul hs using 1
  · rfl
  · norm_num [hexp, D_two]

private theorem L_second_deriv_zero : deriv (deriv L) (Real.log 2) = 0 := by
  rw [deriv_L]
  exact LD_hasDerivAt_log_two.deriv

private theorem L_smooth : ContDiff ℝ ∞ L := by
  have ha := A_smooth
  unfold L
  fun_prop

private theorem L_second_deriv_continuous : Continuous (deriv (deriv L)) := by
  have h := L_smooth.iterate_deriv 2
  change ContDiff ℝ ∞ (deriv (deriv L)) at h
  exact h.continuous

private theorem log_eq (s : ℝ) (hs : -Real.log 2 ≤ s) :
    logMaxModulus candidate s = L s := by
  have h : 1 / 2 ≤ |Real.exp s| := by
    rw [abs_of_pos (Real.exp_pos s)]
    calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hs
  rw [logMaxModulus, maximum_candidate (Real.exp s) h, Real.log_exp]
  rfl

private theorem log_eq_nhds (s : ℝ) (hs : -Real.log 2 < s) :
    logMaxModulus candidate =ᶠ[nhds s] L := by
  filter_upwards [eventually_gt_nhds hs] with u hu
  exact log_eq u hu.le

/-- There exist a transcendental entire function $f$ and a radius $r>0$ with the following property.
Write $M_f(t)=\max_{|z|=t}|f(z)|$ for $t>0$ and $G(s)=\log M_f(e^s)$. Both $G$ and $G'$ are
differentiable at every point sufficiently close to $\log r$ on either punctured side, and both
one-sided limits of $G''(\log t)$ as $t$ tends to $r$ equal zero.

Sources: Hayman and Lingham, Research Problems in Function Theory, arXiv:1809.07200,
Problem 2.18 and Update 2.18, https://arxiv.org/html/1809.07200; R. R. London, A note on
Hadamard's three circles theorem, Bull. London Math. Soc. 9 (1977), no. 2, 182-185,
https://doi.org/10.1112/blms/9.2.182.

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory (New Edition),
arXiv:1809.07200v2 (2018), Update 2.18: 'London [530] has given a positive answer to this question
by constructing an example of the form f(z) = (1 − z)e^{αz+βz²+γz³} for which b(2 + 0) = b(2 − 0) =
0.' -/
public theorem conjecture_holds : conjecture := by
  have hlog : -Real.log 2 < Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have heq := log_eq_nhds (Real.log 2) hlog
  have hreg : ∀ᶠ s in nhds (Real.log 2),
      DifferentiableAt ℝ (logMaxModulus candidate) s ∧
        DifferentiableAt ℝ (deriv (logMaxModulus candidate)) s := by
    filter_upwards [eventually_gt_nhds hlog] with s hs
    have heqs := log_eq_nhds s hs
    have hd : Differentiable ℝ (deriv L) := by
      have h := L_smooth.iterate_deriv 1
      change ContDiff ℝ ∞ (deriv L) at h
      exact h.differentiable (by norm_num)
    exact ⟨(L_hasDerivAt s).differentiableAt.congr_of_eventuallyEq heqs,
      (hd s).congr_of_eventuallyEq heqs.deriv⟩
  have hzero : hadamardB candidate 2 = 0 := by
    exact heq.deriv.deriv_eq.trans L_second_deriv_zero
  have hc : ContinuousAt (deriv (deriv (logMaxModulus candidate))) (Real.log 2) :=
    L_second_deriv_continuous.continuousAt.congr_of_eventuallyEq heq.deriv.deriv
  have hb : ContinuousAt (hadamardB candidate) 2 :=
    hc.comp (Real.continuousAt_log (by norm_num))
  have hlim : Tendsto (hadamardB candidate) (nhds 2) (nhds 0) := by
    simpa only [hzero] using hb.tendsto
  exact ⟨candidate, 2, by norm_num, candidate_entire, candidate_transcendental,
    hreg.filter_mono nhdsWithin_le_nhds, hreg.filter_mono nhdsWithin_le_nhds,
    hlim.mono_left nhdsWithin_le_nhds, hlim.mono_left nhdsWithin_le_nhds⟩

end

end MathlibExt.Analysis.HadamardConvexityEqualityWanted
