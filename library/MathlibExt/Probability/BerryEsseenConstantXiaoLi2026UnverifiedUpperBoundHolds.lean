/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
public import MathlibExt.Probability.BerryEsseenLeftCDF
public import MathlibExt.Probability.EsseenBernoulliAsymptoticLowerBound
public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BerryEsseen.VanBeek.UpperBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.GilPelaez
import MathlibExt.Analysis.ODE.TimeStepping.ThetaRule
import MathlibExt.Probability.BerryEsseen.VanBeek.Frequency

/-!
# The upper bound 0.4395 for the Berry–Esseen constant

This module proves that the optimal i.i.d. Berry–Esseen constant `BerryEsseenConstant.value` is at
most `4395 / 10000`. Everything else in the module is private.

## Main definitions

* `BerryEsseenWanted.xiaoLi2026UnverifiedUpperBound`: the proposition
  `BerryEsseenConstant.value ≤ 4395 / 10000`.

## Main results

* `BerryEsseenWanted.xiaoLi2026UnverifiedUpperBound_holds`: this proposition holds.

## Proof

Let `μ` be a probability law with mean `0`, variance `1` and finite third absolute moment `β`, let
`f` be its characteristic function, let `r = √n`, and let `g(x) = e^{-x²/2}`.

* **Smoothing.** The kernel `c(t) = (1 - t) cot(πt) + 1/π` on `(0, 1)` gives a function that
  approximates the sign function with an error at most `(sin(πy)/(πy))²`. A telescoping identity in
  `y ↦ y + 1` proves this. With the Gil-Pelaez formula for the normal law, the distance of the two
  distribution functions is bounded by integrals of `|f(Tt/r)ⁿ - g(Tt)|`, `g(Tt)` and `|f(Tt/r)|ⁿ`
  against explicit weights.
* **Difference with the normal law.** The derivative of `e^{x²/2} f(x/r)ⁿ` contains the factor
  `f(s) + f'(s)/s` at `s = x/r`. Its modulus is at most `s √(W₀ + W₂ s²)` for `0 < s ≤ 3/2`, where
  `W₀` and `W₂` are explicit quadratic polynomials in `β`, and at most `s (β + s)/2` for all
  `0 < s`.
* **Modulus.** Every majorant `cos y ≤ 1 + c - a y² + b y³` on `y ≥ 0` with `b ≥ 0` gives
  `|f(s)|² ≤ 1 + c - 2 a s² + 2 b (β + 1) s³` for `s ≥ 0`, because `E|X - X'|³ ≤ 2 (β + 1)` for
  independent copies. Thirty such majorants are verified, and twenty-eight are selected by the
  grids.
* **Grid.** These estimates are combined on a grid of 400 or 800 cells. The resulting inequalities
  are evaluated in fixed-point natural number arithmetic with directed rounding; the last comparison
  for large `n` uses integers. The kernel runs these evaluations through `decide +kernel`, and each
  evaluator is proved sound.
* **Cases.** If `β ≥ 2.2755 √n`, the trivial bound `1` suffices. Otherwise, for each `n ≤ 21` the
  range of `β` is covered by finitely many intervals. For `n ≥ 22` the range
  `1/10 < (β + 1)/√n` is covered by finitely many intervals of `(β + 1)/√n`, on each of which the
  bound for all `β` reduces to a quadratic inequality for `β < 3` and a linear one for `β ≥ 3`.
  The range `(β + 1)/√n ≤ 1/10` is treated with Gaussian moments.

Source: catalogue C19a, explicitly unverified XL2026 row.
-/

namespace BerryEsseenWanted.UpperBound4395

/-! ### Taylor bounds for sine and cosine -/

section
open Real Set

private lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hn : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have h : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy; rw [interior_Ici] at hy; exact hn y hy.le
  simpa [h0] using h (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx

private lemma sin_ge_cubic {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 6 ≤ sin y := by
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp
  · exact (sin_gt_sub_cube hy).le

private lemma cos_le_quartic (y : ℝ) : cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
  have key : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := fun y hy => by
    have h := nonneg_of_hasDerivAt (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
      (f' := fun y => sin y - (y - y ^ 3 / 6)) (by simp)
      (fun x => by
        refine ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (hasDerivAt_cos x)).congr_deriv ?_
        push_cast; ring)
      (fun x hx => by linarith [sin_ge_cubic hx]) hy
    linarith
  have := key |y| (abs_nonneg y)
  rwa [cos_abs, Even.pow_abs (by decide), Even.pow_abs (by decide)] at this

private lemma sin_le_quintic {y : ℝ} (hy : 0 ≤ y) : sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt (f := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - sin y)
    (f' := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - cos y) (by simp)
    (fun x => by
      refine ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (hasDerivAt_sin x)).congr_deriv ?_
      push_cast; ring)
    (fun x _ => by linarith [cos_le_quartic x]) hy
  linarith

private lemma cos_ge_sextic {y : ℝ}
    (hy : 0 ≤ y) : 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ cos y := by
  have h := nonneg_of_hasDerivAt (f := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
    (f' := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - sin y) (by simp)
    (fun x => by
      refine ((hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720))).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by linarith [sin_le_quintic hx]) hy
  linarith

private lemma abs_sin_sub_mul_cos_le {y : ℝ} (hy : 0 ≤ y) : |sin y - y * cos y| ≤ y ^ 3 / 3 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y => sin y - y * cos y) (x * sin x) x := fun x => by
    refine ((hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))).congr_deriv ?_
    simp only [id]; ring
  have hc : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := fun x => by
    refine ((hasDerivAt_pow 3 x).div_const 3).congr_deriv ?_
    push_cast; ring
  rw [abs_le]; constructor
  · have h := nonneg_of_hasDerivAt (f := fun y => (sin y - y * cos y) + y ^ 3 / 3)
      (f' := fun x => x * sin x + x ^ 2) (by simp) (fun x => (hd x).add (hc x))
      (fun x hx => by nlinarith [neg_abs_le (sin x), abs_sin_le_abs (x := x), abs_of_nonneg hx]) hy
    linarith
  · have h := nonneg_of_hasDerivAt (f := fun y => y ^ 3 / 3 - (sin y - y * cos y))
      (f' := fun x => x ^ 2 - x * sin x) (by simp) (fun x => (hc x).sub (hd x))
      (fun x hx => by nlinarith [sin_le hx]) hy
    linarith

/-- `1 - x² - cos sx + x sin(sx)/s ≤ s²(x²+1)/6`. -/
private lemma rho_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    x / s * sin (s * x) - cos (s * x) ≤ x ^ 2 - 1 + s ^ 2 * (x ^ 2 + 1) / 6 := by
  have key : ∀ x : ℝ, 0 ≤ x →
      x / s * sin (s * x) - cos (s * x) ≤ x ^ 2 - 1 + s ^ 2 * (x ^ 2 + 1) / 6 := fun x hx => by
    set y := s * x with hy
    have hy0 : 0 ≤ y := by positivity
    have hsin := sin_le hy0
    -- multiply by `s^2`
    have goal2 : y * sin y + s ^ 2 * (1 - cos y - y ^ 2 / 6) ≤ y ^ 2 + s ^ 4 / 6 := by
      rcases le_or_gt (12 : ℝ) (y ^ 2) with hb | hb
      · have h1 : 1 - cos y - y ^ 2 / 6 ≤ 0 := by linarith [neg_one_le_cos y]
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 (neg_nonpos.2 (sq_nonneg s)),
          mul_le_mul_of_nonneg_left hsin hy0, sq_nonneg (s ^ 2)]
      · have h1 := cos_ge_sextic hy0
        have h2 := sin_le_quintic hy0
        have h3 : y * sin y ≤ y ^ 2 - y ^ 4 / 6 + y ^ 6 / 120 := by
          nlinarith [mul_le_mul_of_nonneg_left h2 hy0]
        have h4 : s ^ 2 * (1 - cos y - y ^ 2 / 6) ≤
            s ^ 2 * (y ^ 2 * (1 / 3 - y ^ 2 / 24 + y ^ 4 / 720)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg s)
        have h5 : ∀ z : ℝ, 0 ≤ z → z < 12 →
            (1 / 3 - z / 24 + z ^ 2 / 720) ^ 2 ≤ 1 / 9 - z / 180 := fun z h0 h12 => by
          have : 0 ≤ z * (1 / 45 - (1 / 576 + 1 / 1080) * z + z ^ 2 / 8640 - z ^ 3 / 518400) := by
            refine mul_nonneg h0 ?_
            nlinarith [mul_nonneg h0 (sub_nonneg.2 h12.le), sq_nonneg (z - 11), sq_nonneg (z - 8),
              mul_nonneg h0 (sq_nonneg (z - 12)), mul_nonneg h0 (sq_nonneg (z - 10))]
          nlinarith
        have h6 := h5 (y ^ 2) (sq_nonneg y) hb
        set P := 1 / 3 - y ^ 2 / 24 + (y ^ 2) ^ 2 / 720 with hP
        have h7 : s ^ 2 * (y ^ 2 * P) ≤ s ^ 4 / 6 + 3 / 2 * (y ^ 4 * P ^ 2) := by
          nlinarith [sq_nonneg (s ^ 2 / 3 - y ^ 2 * P)]
        have h8 : y ^ 4 * P ^ 2 ≤ y ^ 4 * (1 / 9 - y ^ 2 / 180) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
        have h9 : (1 / 3 - y ^ 2 / 24 + y ^ 4 / 720) = P := by rw [hP]; ring
        rw [h9] at h4
        nlinarith
    have hx' : x = y / s := by rw [hy]; field_simp
    have e1 : x / s * sin y - cos y = (y * sin y + s ^ 2 * (1 - cos y - y ^ 2 / 6)) / s ^ 2
        - 1 + y ^ 2 / 6 := by rw [hx']; field_simp; ring
    have e2 : x ^ 2 - 1 + s ^ 2 * (x ^ 2 + 1) / 6 = (y ^ 2 + s ^ 4 / 6) / s ^ 2 - 1 + y ^ 2 / 6 :=
        by
      rw [hx']; field_simp; ring
    rw [e1, e2]
    have := div_le_div_of_nonneg_right goal2 (sq_nonneg s)
    linarith
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rw [mul_neg, sin_neg, cos_neg, neg_sq] at this
    have e : -x / s * -sin (s * x) = x / s * sin (s * x) := by ring
    rwa [e] at this

end

/-! ### Moments of standardized laws -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma int_id (h : IsStandardizedLaw μ) : Integrable (fun x : ℝ => x) μ := by
  have := h.probability
  exact h.third_moment.integrable (by norm_num)

private lemma int_sq (h : IsStandardizedLaw μ) : Integrable (fun x : ℝ => x ^ 2) μ := by
  have := h.probability
  exact (h.third_moment.mono_exponent (p := 2) (by norm_num)).integrable_sq

private lemma int_abs (h : IsStandardizedLaw μ) : Integrable (fun x : ℝ => |x|) μ := (int_id h).abs

private lemma integral_abs_le (h : IsStandardizedLaw μ) : ∫ x, |x| ∂μ ≤ 1 := by
  have := h.probability
  have h1 : ∫ x, |x| ∂μ ≤ ∫ x, (1 / 2 + x ^ 2 / 2) ∂μ :=
    integral_mono (int_abs h) ((integrable_const _).add ((int_sq h).div_const 2))
      (fun x => by nlinarith [sq_nonneg (|x| - 1), sq_abs x])
  have e : ∫ x, (1 / 2 + x ^ 2 / 2) ∂μ = 1 / 2 + 1 / 2 := by
    rw [integral_add (integrable_const _) ((int_sq h).div_const 2)]
    congr 1
    · simp
    · rw [integral_div, BerryEsseen.VanBeek.second_moment h]
  linarith

/-- Expectation bound from a pointwise quadratic-cubic majorant. -/
private lemma expect_le (h : IsStandardizedLaw μ) {f : ℝ → ℝ} (hf : Integrable f μ) {A B C D E : ℝ}
    (hE : 0 ≤ E) (hle : ∀ x, f x ≤ A + B * x + C * x ^ 2 + D * |x| ^ 3 + E * |x|) :
    ∫ x, f x ∂μ ≤ A + C + D * thirdMoment μ + E := by
  have := h.probability
  have i1 : Integrable (fun x : ℝ => A + B * x) μ :=
      (integrable_const _).add ((int_id h).const_mul B)
  have i2 : Integrable (fun x : ℝ => A + B * x + C * x ^ 2) μ := i1.add ((int_sq h).const_mul C)
  have i3 : Integrable (fun x : ℝ => A + B * x + C * x ^ 2 + D * |x| ^ 3) μ :=
    i2.add ((thirdMoment_integrable h).const_mul D)
  have h1 := integral_mono hf (i3.add ((int_abs h).const_mul E)) hle
  have e : ∫ x, (A + B * x + C * x ^ 2 + D * |x| ^ 3 + E * |x|) ∂μ =
      A + C + D * thirdMoment μ + E * ∫ x, |x| ∂μ := by
    rw [integral_add i3 ((int_abs h).const_mul E), integral_add i2
      ((thirdMoment_integrable h).const_mul D), integral_add i1 ((int_sq h).const_mul C),
      integral_add (integrable_const _) ((int_id h).const_mul B)]
    have e0 : ∫ a, B * a ∂μ = 0 := by rw [integral_const_mul, h.mean_zero, mul_zero]
    have e1 : ∫ _, A ∂μ = A := by simp
    rw [e0, e1, integral_const_mul, integral_const_mul, integral_const_mul,
      BerryEsseen.VanBeek.second_moment h, thirdMoment]
    ring
  simp only [Pi.add_apply] at h1
  rw [e] at h1
  nlinarith [integral_abs_le h]

/-- `(E |X||X²-1|)² ≤ (β-1)(β+7/4)`. -/
private lemma sq_integral_abs_mul_le (h : IsStandardizedLaw μ) :
    (∫ x, |x| * |x ^ 2 - 1| ∂μ) ^ 2 ≤ (thirdMoment μ - 1) * (thirdMoment μ + 7 / 4) := by
  have := h.probability
  set M := ∫ x, |x| * |x ^ 2 - 1| ∂μ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => by positivity
  have hint : Integrable (fun x : ℝ => |x| * |x ^ 2 - 1|) μ := by
    refine ((thirdMoment_integrable h).add (int_abs h)).mono' (by fun_prop) (ae_of_all _ fun x =>
        ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : |x ^ 2 - 1| ≤ |x| ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_abs x, sq_nonneg x]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg x)]
  have key : ∀ l : ℝ, 0 ≤ (thirdMoment μ - 1) * (l * l) + (-(2 * M)) * l +
      (thirdMoment μ + 7 / 4) := by
    intro l
    have hb := BerryEsseen.VanBeek.third_moment_ge_one h
    rcases le_or_gt l 0 with hl | hl
    · nlinarith [mul_nonneg hM0 (neg_nonneg.2 hl), mul_nonneg (sub_nonneg.2 hb) (mul_self_nonneg l)]
    · have h1 := expect_le h (f := fun x => 2 * l * (|x| * |x ^ 2 - 1|)) (hint.const_mul _)
        (A := l * l / 2) (B := 0) (C := 3 / 2 - l * l * (3 / 2)) (D := l * l + 1) (E := 1 / 4)
        (by norm_num) (fun x => by
          have e : |x ^ 2 - 1| = |(|x| - 1)| * (|x| + 1) := by
            rw [← sq_abs x, show |x| ^ 2 - 1 = (|x| - 1) * (|x| + 1) by ring, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| + 1)]
          have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          rw [e, hx2]
          have hu : 0 ≤ |x| := abs_nonneg x
          generalize |x| = u at *
          have hd2 : |u - 1| ^ 2 = (u - 1) ^ 2 := sq_abs _
          generalize |u - 1| = d at *
          have hq : 0 < u + 1 / 2 := by positivity
          -- `2 l u d (u+1) ≤ l² d² (u+1/2) + u²(u+1)²/(u+1/2)`
          have h2 : 2 * l * (u * (d * (u + 1))) ≤
              l * l * (d ^ 2 * (u + 1 / 2)) + u ^ 2 * (u + 1) ^ 2 / (u + 1 / 2) := by
            rw [← sub_nonneg]
            have : l * l * (d ^ 2 * (u + 1 / 2)) + u ^ 2 * (u + 1) ^ 2 / (u + 1 / 2) -
                2 * l * (u * (d * (u + 1))) =
                (l * d * (u + 1 / 2) - u * (u + 1)) ^ 2 / (u + 1 / 2) := by field_simp; ring
            rw [this]; positivity
          have h3 : u ^ 2 * (u + 1) ^ 2 / (u + 1 / 2) ≤ u ^ 3 + 3 / 2 * u ^ 2 + 1 / 4 * u := by
            rw [div_le_iff₀ hq]; nlinarith
          rw [hd2] at h2
          nlinarith)
      rw [integral_const_mul] at h1
      nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

end

/-! ### Real and imaginary parts of `f + f'/s` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- integral giving `Re (s f(s) + f'(s)) / s` for `s ≠ 0` (and `1` for probability laws at
`s = 0`) -/
private noncomputable def reQ (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ x,
    (cos (s * x) - x / s * sin (s * x)) ∂μ
private noncomputable def imQ (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ x,
    (sin (s * x) + x / s * cos (s * x)) ∂μ

private lemma int_reQ (h : IsStandardizedLaw μ) (s : ℝ) :
    Integrable (fun x => cos (s * x) - x / s * sin (s * x)) μ := by
  have := h.probability
  refine ((integrable_const (1 : ℝ)).add ((int_abs h).div_const |s|)).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_div]
  exact add_le_add (abs_cos_le_one _) (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))

private lemma int_imQ (h : IsStandardizedLaw μ) (s : ℝ) :
    Integrable (fun x => sin (s * x) + x / s * cos (s * x)) μ := by
  have := h.probability
  refine ((integrable_const (1 : ℝ)).add ((int_abs h).div_const |s|)).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div]
  exact add_le_add (abs_sin_le_one _) (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))

private lemma neg_reQ_le (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s) : -reQ μ s ≤ s ^ 2 / 3 := by
  have h1 := expect_le h (int_reQ h s).neg (A := -1 + s ^ 2 / 6) (B := 0) (C := 1 + s ^ 2 / 6)
    (D := 0) (E := 0) le_rfl (fun x => by
      have := rho_le hs x
      simp only [Pi.neg_apply]; linarith)
  simp only [Pi.neg_apply, integral_neg] at h1
  unfold reQ; linarith

/-- even factor of the normalised odd remainder function -/
private noncomputable def hQ (s x : ℝ) : ℝ := (1 - cos (s * x)) / s ^ 2 +
    (1 - sin (s * x) / (s * x))

private lemma hQ_deriv {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (hQ s) (sin (s * x) / s + (sin (s * x) - s * x * cos (s * x)) / (s * x ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => s * x) s x := by simpa using (hasDerivAt_id x).const_mul s
  have h2 := (h1.cos.const_sub 1).div_const (s ^ 2)
  have h3 := (h1.sin.div h1 (by positivity)).const_sub 1
  refine (h2.add h3).congr_deriv ?_
  field_simp; ring

private lemma hQ_deriv_bound {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    |sin (s * x) / s + (sin (s * x) - s * x * cos (s * x)) / (s * x ^ 2)| ≤
      2 * (1 / 2 + s ^ 2 / 6) * x := by
  have hy : 0 ≤ s * x := by positivity
  have h1 : |sin (s * x) / s| ≤ x := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have := abs_sin_le_abs (x := s * x)
    rw [abs_of_nonneg hy] at this; linarith
  have h2 : |(sin (s * x) - s * x * cos (s * x)) / (s * x ^ 2)| ≤ s ^ 2 * x / 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < s * x ^ 2), div_le_iff₀ (by positivity)]
    refine (abs_sin_sub_mul_cos_le hy).trans (le_of_eq ?_); ring
  refine (abs_add_le _ _).trans ?_
  linarith

private lemma hQ_lip {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    |hQ s x - hQ s 1| ≤ (1 / 2 + s ^ 2 / 6) * |x ^ 2 - 1| := by
  set C := 1 / 2 + s ^ 2 / 6 with hC
  have hq : ∀ y : ℝ, HasDerivAt (fun x : ℝ => C * x ^ 2) (2 * C * y) y := fun y => by
    refine ((hasDerivAt_pow 2 y).const_mul C).congr_deriv ?_
    push_cast; ring
  have m1 : MonotoneOn (fun x => C * x ^ 2 - hQ s x) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun y hy => ((hq y).sub (hQ_deriv hs hy)).continuousAt.continuousWithinAt)
      (fun y hy => ((hq y).sub (hQ_deriv hs (by simpa using hy))).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ioi] at hy
    have := (abs_le.1 (hQ_deriv_bound hs hy)).2
    rw [← hC] at this; linarith
  have m2 : MonotoneOn (fun x => C * x ^ 2 + hQ s x) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun y hy => ((hq y).add (hQ_deriv hs hy)).continuousAt.continuousWithinAt)
      (fun y hy => ((hq y).add (hQ_deriv hs (by simpa using hy))).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ioi] at hy
    have := (abs_le.1 (hQ_deriv_bound hs hy)).1
    rw [← hC] at this; linarith
  have h1' : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  rcases le_total 1 x with h | h
  · have a := m1 h1' hx h
    have b := m2 h1' hx h
    simp only at a b
    rw [abs_of_nonneg (by nlinarith : 0 ≤ x ^ 2 - 1), abs_le]
    constructor <;> nlinarith
  · have a := m1 hx h1' h
    have b := m2 hx h1' h
    simp only at a b
    rw [abs_of_nonpos (by nlinarith : x ^ 2 - 1 ≤ 0), abs_le]
    constructor <;> nlinarith

private lemma im_pointwise {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |sin (s * x) + x / s * cos (s * x) - (1 / s + s - s * hQ s 1) * x| ≤
      s * (1 / 2 + s ^ 2 / 6) * (|x| * |x ^ 2 - 1|) := by
  have key : ∀ x : ℝ, 0 < x → |sin (s * x) + x / s * cos (s * x) - (1 / s + s - s * hQ s 1) * x| ≤
      s * (1 / 2 + s ^ 2 / 6) * (|x| * |x ^ 2 - 1|) := fun x hx => by
    have e : sin (s * x) + x / s * cos (s * x) - (1 / s + s - s * hQ s 1) * x =
        -(s * x * (hQ s x - hQ s 1)) := by
      generalize hQ s 1 = H
      unfold hQ; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < s * x), abs_of_pos hx]
    have := mul_le_mul_of_nonneg_left (hQ_lip hs hx) (by positivity : 0 ≤ s * x)
    linarith
  rcases lt_trichotomy x 0 with h | h | h
  · have := key (-x) (by linarith)
    rw [mul_neg, sin_neg, cos_neg, neg_sq, abs_neg] at this
    refine le_trans (le_of_eq ?_) this
    rw [← abs_neg]; congr 1; ring
  · subst h; simp
  · exact key x h

private lemma imQ_sq_le (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s) :
    imQ μ s ^ 2 ≤ s ^ 2 * (1 / 2 + s ^ 2 / 6) ^ 2 *
      ((thirdMoment μ - 1) * (thirdMoment μ + 7 / 4)) := by
  have := h.probability
  have e : imQ μ s = ∫ x, (sin (s * x) + x / s * cos (s * x) - (1 / s + s - s * hQ s 1) * x) ∂μ :=
      by
    rw [integral_sub (int_imQ h s) ((int_id h).const_mul _), integral_const_mul, h.mean_zero]
    simp [imQ]
  have hint : Integrable (fun x : ℝ => |x| * |x ^ 2 - 1|) μ := by
    refine ((thirdMoment_integrable h).add (int_abs h)).mono' (by fun_prop) (ae_of_all _ fun x =>
        ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : |x ^ 2 - 1| ≤ |x| ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_abs x, sq_nonneg x]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg x)]
  have h1 : |imQ μ s| ≤ s * (1 / 2 + s ^ 2 / 6) * ∫ x, |x| * |x ^ 2 - 1| ∂μ := by
    rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun x => im_pointwise hs x)
  have h2 := sq_integral_abs_mul_le h
  have h3 := mul_self_le_mul_self (abs_nonneg _) h1
  rw [← sq, sq_abs] at h3
  refine h3.trans ?_
  have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s ^ 2 * (1 / 2 + s ^ 2 / 6) ^ 2)
  nlinarith

end

/-! ### Modulus of the characteristic function -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma cube_abs_sub_le (x y : ℝ) :
    |x - y| ^ 3 ≤ |x| ^ 3 + |y| ^ 3 + (|x| * |y| - 2 * (x * y)) * (|x| + |y|) := by
  have key : ∀ x y : ℝ, y ≤ x →
      |x - y| ^ 3 ≤ |x| ^ 3 + |y| ^ 3 + (|x| * |y| - 2 * (x * y)) * (|x| + |y|) := fun x y hd => by
    rw [abs_of_nonneg (sub_nonneg.2 hd)]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith [mul_nonneg hy (sq_nonneg (x - y))]
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]; nlinarith
    · have h1 : x = 0 := le_antisymm hx (hy.trans hd)
      have h2 : y = 0 := le_antisymm (hd.trans hx) hy
      subst h1; subst h2; simp
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]
      nlinarith [mul_nonneg (neg_nonneg.2 hx) (sq_nonneg (x - y))]
  rcases le_total y x with hd | hd
  · exact key x y hd
  · have := key y x hd
    rw [abs_sub_comm]; linarith

private lemma normSq_charFun (h : IsStandardizedLaw μ) (s : ℝ) :
    ‖charFun μ s‖ ^ 2 = ∫ x, ∫ y, cos (s * (x - y)) ∂μ ∂μ := by
  have := h.probability
  have ic : Integrable (fun x : ℝ => cos (s * x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => abs_cos_le_one _)
  have is : Integrable (fun x : ℝ => sin (s * x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => abs_sin_le_one _)
  have hexp : Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hre : (charFun μ s).re = ∫ x, cos (s * x) ∂μ := by
    rw [charFun_apply_real]
    have := integral_re hexp
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    simp_rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (charFun μ s).im = ∫ x, sin (s * x) ∂μ := by
    rw [charFun_apply_real]
    have := integral_im hexp
    simp only [RCLike.im_to_complex] at this
    rw [← this]
    simp_rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hin : ∀ x, ∫ y, cos (s * (x - y)) ∂μ =
      cos (s * x) * (∫ y, cos (s * y) ∂μ) + sin (s * x) * ∫ y, sin (s * y) ∂μ := fun x => by
    rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (ic.const_mul _) (is.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only; rw [mul_sub, cos_sub]
  simp_rw [hin]
  rw [integral_add (ic.mul_const _) (is.mul_const _), integral_mul_const, integral_mul_const,
    ← hre, ← him, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- modulus bound from a quadratic-cubic majorant of the cosine -/
private lemma normSq_charFun_le (h : IsStandardizedLaw μ) {a b c : ℝ} (hb : 0 ≤ b)
    (hd : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 + c - a * y ^ 2 + b * y ^ 3) {s : ℝ} (hs : 0 ≤ s) :
    ‖charFun μ s‖ ^ 2 ≤ 1 + c - 2 * a * s ^ 2 + 2 * b * (thirdMoment μ + 1) * s ^ 3 := by
  have hP := h.probability
  set β := thirdMoment μ
  rw [normSq_charFun h]
  have hin : ∀ x, ∫ y, cos (s * (x - y)) ∂μ ≤ (1 + c - a * s ^ 2 * (x ^ 2 + 1)) +
      b * s ^ 3 * (|x| ^ 3 + β + x ^ 2 + |x|) - b * s ^ 3 * 2 * x * ∫ y, y * |y| ∂μ := fun x => by
    have hyy : Integrable (fun y : ℝ => y * |y|) μ := by
      refine (int_sq h).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq, sq_abs]
    have i0 : Integrable (fun y : ℝ => cos (s * (x - y))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => abs_cos_le_one _)
    have h1 := expect_le h (f := fun y => cos (s * (x - y)) + b * s ^ 3 * 2 * x * (y * |y|))
      (i0.add (hyy.const_mul _)) (A := 1 + c - a * s ^ 2 * x ^ 2 + b * s ^ 3 * |x| ^ 3)
      (B := 2 * a * s ^ 2 * x - 2 * (b * s ^ 3) * x * |x|) (C := b * s ^ 3 * |x| - a * s ^ 2)
      (D := b * s ^ 3) (E := b * s ^ 3 * x ^ 2) (by positivity) (fun y => by
        have h2 := hd |s * (x - y)| (abs_nonneg _)
        rw [cos_abs, sq_abs, abs_mul, abs_of_nonneg hs, mul_pow] at h2
        have h3 := mul_le_mul_of_nonneg_left (cube_abs_sub_le x y) (by positivity : 0 ≤ b * s ^ 3)
        have e1 : |x| ^ 2 = x ^ 2 := sq_abs x
        have e2 : |y| ^ 2 = y ^ 2 := sq_abs y
        have e3 : (|x| * |y| - 2 * (x * y)) * (|x| + |y|) =
          x ^ 2 * |y| + |x| * y ^ 2 - 2 * x * |x| * y - 2 * x * (y * |y|) := by
          rw [← e1, ← e2]; ring
        rw [e3] at h3
        nlinarith)
    rw [integral_add i0 (hyy.const_mul _), integral_const_mul] at h1
    linarith
  have hF : Integrable (fun x => ∫ y, cos (s * (x - y)) ∂μ) μ := by
    have : Integrable (Function.uncurry fun x y : ℝ => cos (s * (x - y))) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mono' (by unfold Function.uncurry; fun_prop)
        (ae_of_all _ fun x => abs_cos_le_one _)
    exact this.integral_prod_left
  have h2 := expect_le h hF (A := 1 + c - a * s ^ 2 + b * s ^ 3 * β)
    (B := -(b * s ^ 3 * 2 * ∫ y, y * |y| ∂μ)) (C := b * s ^ 3 - a * s ^ 2) (D := b * s ^ 3)
    (E := b * s ^ 3) (by positivity) (fun x => by nlinarith [hin x])
  refine h2.trans (le_of_eq ?_); ring

end

/-! ### Derivative of the characteristic function -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma hasDerivAt_charFun_std (h : IsStandardizedLaw μ) (s : ℝ) :
    HasDerivAt (charFun μ) (∫ x : ℝ, (x * Complex.I) * Complex.exp (s * x * Complex.I) ∂μ) s := by
  have := h.probability
  have e : charFun μ = fun s : ℝ => ∫ x : ℝ, Complex.exp (s * x * Complex.I) ∂μ := by
    funext s; exact charFun_apply_real s
  rw [e]
  have hexp : ∀ s : ℝ, Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I)) μ := fun s => by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => |x|)
    (F' := fun (s : ℝ) (x : ℝ) => (x * Complex.I) * Complex.exp (s * x * Complex.I))
    (Metric.ball_mem_nhds s one_pos) (.of_forall fun s => (hexp s).aestronglyMeasurable) (hexp s)
    (by fun_prop) (ae_of_all _ fun x t _ => ?_) (int_abs h) (ae_of_all _ fun x t _ => ?_)).2
  · rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]; simp
  · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * x * Complex.I) (x * Complex.I) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (x : ℂ)).mul_const Complex.I
    refine h1.cexp.congr_deriv ?_; ring

end

/-! ### Norm of `f + f'/s` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma integral_ofReal_add_mul_I {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x : ℝ, ((f x : ℝ) : ℂ) + ((g x : ℝ) : ℂ) * Complex.I ∂μ =
      ((∫ x, f x ∂μ : ℝ) : ℂ) + ((∫ x, g x ∂μ : ℝ) : ℂ) * Complex.I := by
  have i1 : Integrable (fun x => ((f x : ℝ) : ℂ)) μ := hf.ofReal
  have i2 : Integrable (fun x => ((g x : ℝ) : ℂ)) μ := hg.ofReal
  rw [integral_add i1 (i2.mul_const _), integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal]

/-- `f(s) + f'(s)/s` in terms of its real and imaginary parts -/
private lemma normSq_Q (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s) :
    ‖charFun μ s + (∫ x : ℝ, (x * Complex.I) * Complex.exp (s * x * Complex.I) ∂μ) / s‖ ^ 2 =
      reQ μ s ^ 2 + imQ μ s ^ 2 := by
  have := h.probability
  have hexp : Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hx : Integrable (fun x : ℝ => (x * Complex.I) * Complex.exp (s * x * Complex.I)) μ := by
    refine (int_abs h).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]; simp
  have e : charFun μ s + (∫ x : ℝ, (x * Complex.I) * Complex.exp (s * x * Complex.I) ∂μ) / s =
      ∫ x : ℝ, ((cos (s * x) - x / s * sin (s * x) : ℝ) : ℂ) +
        ((sin (s * x) + x / s * cos (s * x) : ℝ) : ℂ) * Complex.I ∂μ := by
    rw [charFun_apply_real, ← integral_div, ← integral_add hexp (hx.div_const _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : Complex.exp (s * x * Complex.I) = cos (s * x) + sin (s * x) * Complex.I := by
      rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp only [h1]
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    generalize cos (s * x) = c
    generalize sin (s * x) = d
    push_cast; field_simp
    linear_combination (x * d : ℂ) * Complex.I_sq
  have e2 : (∫ x : ℝ, ((cos (s * x) - x / s * sin (s * x) : ℝ) : ℂ) +
        ((sin (s * x) + x / s * cos (s * x) : ℝ) : ℂ) * Complex.I ∂μ) =
      (reQ μ s : ℂ) + (imQ μ s : ℂ) * Complex.I :=
    integral_ofReal_add_mul_I (int_reQ h s) (int_imQ h s)
  rw [e, e2, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

end

/-! ### The interpolating function `e^{x²/2} f(x/r)ⁿ` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- the interpolating function `Ψ(x) = e^{x²/2} f(x/r)^n`, `r² = n` -/
private noncomputable def Psi (μ : Measure ℝ) (n : ℕ) (r x : ℝ) : ℂ :=
  Complex.ofReal (exp (x ^ 2 / 2)) * charFun μ (x / r) ^ n

private lemma hasDerivAt_Psi (h : IsStandardizedLaw μ) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrn : r ^ 2 = n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Psi μ n r) (Complex.ofReal (exp (x ^ 2 / 2) * x) * charFun μ (x / r) ^ (n - 1) *
      (charFun μ (x / r) + (∫ y : ℝ, (y * Complex.I) *
        Complex.exp ((x / r : ℝ) * y * Complex.I) ∂μ) / (x / r : ℝ))) x := by
  have h1 : HasDerivAt (fun x : ℝ => exp (x ^ 2 / 2)) (exp (x ^ 2 / 2) * x) x := by
    refine (((hasDerivAt_pow 2 x).div_const 2).exp).congr_deriv ?_
    push_cast; ring
  have h2 : HasDerivAt (fun x : ℝ => x / r) (1 / r) x := (hasDerivAt_id x).div_const r
  have h3 := (hasDerivAt_charFun_std h (x / r)).scomp x h2
  have h4 := (h1.ofReal_comp).mul (h3.pow n)
  refine h4.congr_deriv ?_
  simp only [Function.comp, Complex.real_smul, Pi.pow_apply]
  generalize charFun μ (x / r) = F
  generalize (∫ y : ℝ, (y * Complex.I) * Complex.exp ((x / r : ℝ) * y * Complex.I) ∂μ) = G
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn' : (n : ℂ) = (r : ℂ) ^ 2 := by exact_mod_cast hrn.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hn']; simp only [Nat.add_sub_cancel]
  push_cast; field_simp; ring

end

/-! ### Bounds for `f + f'/s` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma reQ_sq_le (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s)
    (hR : ∀ x : ℝ, 0 ≤ x → cos (s * x) - x / s * sin (s * x) ≤
      1 - x ^ 2 + 7 / 10 * s * (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2)) :
    reQ μ s ^ 2 ≤ s ^ 2 * (s ^ 2 / 9 + 49 / 100 * (thirdMoment μ - 1) ^ 2) := by
  have h1 := neg_reQ_le h hs
  have h2 : reQ μ s ≤ 7 / 10 * s * (thirdMoment μ - 1) := by
    have h3 := expect_le h (int_reQ h s) (A := 1 + 7 / 10 * s * (1 / 2)) (B := 0)
      (C := -1 - 7 / 10 * s * (3 / 2)) (D := 7 / 10 * s) (E := 0) le_rfl (fun x => by
        have h4 := hR |x| (abs_nonneg x)
        have e1 : cos (s * |x|) - |x| / s * sin (s * |x|) = cos (s * x) - x / s * sin (s * x) := by
          rcases abs_choice x with hx | hx <;> rw [hx]
          rw [mul_neg, cos_neg, sin_neg]; ring
        rw [e1, sq_abs] at h4
        nlinarith)
    unfold reQ; linarith
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  rcases le_total 0 (reQ μ s) with hq | hq
  · have := mul_self_le_mul_self hq h2
    nlinarith [sq_nonneg (s ^ 2)]
  · have := mul_self_le_mul_self (neg_nonneg.2 hq) h1
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (thirdMoment μ - 1))]

private noncomputable def W0 (b : ℝ) : ℝ := (b - 1) * (b + 7 / 4) / 4 + 49 / 100 * (b - 1) ^ 2
private noncomputable def W2 (b : ℝ) : ℝ := 23 / 100 * ((b - 1) * (b + 7 / 4)) + 1 / 9

/-- moderate third moments: `|f + f'/s|² ≤ s² (W0 + W2 s²)` -/
private lemma normSq_Q_le (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 3 / 2)
    (hR : ∀ x : ℝ, 0 ≤ x → cos (s * x) - x / s * sin (s * x) ≤
      1 - x ^ 2 + 7 / 10 * s * (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2)) :
    ‖charFun μ s + (∫ x : ℝ, (x * Complex.I) * Complex.exp (s * x * Complex.I) ∂μ) / s‖ ^ 2 ≤
      s ^ 2 * (W0 (thirdMoment μ) + W2 (thirdMoment μ) * s ^ 2) := by
  rw [normSq_Q h hs]
  have h1 := reQ_sq_le h hs hR
  have h2 := imQ_sq_le h hs
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  set β := thirdMoment μ
  have hP : 0 ≤ (β - 1) * (β + 7 / 4) := mul_nonneg (by linarith) (by linarith)
  have hc : (1 / 2 + s ^ 2 / 6) ^ 2 ≤ 1 / 4 + 23 / 100 * s ^ 2 := by
    have : s ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 this)]
  have h3 : s ^ 2 * (1 / 2 + s ^ 2 / 6) ^ 2 * ((β - 1) * (β + 7 / 4)) ≤
      s ^ 2 * (1 / 4 + 23 / 100 * s ^ 2) * ((β - 1) * (β + 7 / 4)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg s)) hP
  unfold W0 W2
  nlinarith

private lemma norm_exp_sub_le (y : ℝ) :
    ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I‖ ≤ y ^ 2 / 2 := by
    intro y hy
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (y * Complex.I) - 1 - y * Complex.I)
        ((Complex.exp (x * Complex.I) - 1) * Complex.I) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
      refine ((h1.cexp.sub_const 1).sub h1).congr_deriv ?_; ring
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      (B := fun x => x ^ 2 / 2) (B' := fun x => x) (by simp)
      (fun x => by
        refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
        push_cast; ring)
      (fun x hx => by
        rw [norm_mul, Complex.norm_I, mul_one, mul_comm (x : ℂ)]
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
        rwa [Real.norm_eq_abs, abs_of_nonneg hx.1] at this)
    exact this (right_mem_Icc.2 hy)
  rcases le_total 0 y with h | h
  · exact key y h
  · have h1 := key (-y) (by linarith)
    rw [← Complex.norm_conj] at h1
    simpa [← Complex.exp_conj, sub_eq_add_neg] using h1

/-- all third moments: `|f + f'/s| ≤ s (β + s) / 2` -/
private lemma norm_Q_le (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s) :
    ‖charFun μ s + (∫ x : ℝ, (x * Complex.I) * Complex.exp (s * x * Complex.I) ∂μ) / s‖ ≤
      s * ((thirdMoment μ + s) / 2) := by
  have := h.probability
  have hexp : Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hx : Integrable (fun x : ℝ => (x * Complex.I) * Complex.exp (s * x * Complex.I)) μ := by
    refine (int_abs h).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]; simp
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set P : ℝ → ℂ := fun x => (1 + x / s * Complex.I) *
    (Complex.exp ((s * x : ℝ) * Complex.I) - 1 - (s * x : ℝ) * Complex.I) with hP
  have hbound : ∀ x : ℝ, ‖P x‖ ≤ s ^ 2 / 2 * x ^ 2 + s / 2 * |x| ^ 3 := fun x => by
    rw [hP]; simp only [norm_mul]
    have h1 := norm_exp_sub_le (s * x)
    have h2 : ‖(1 + x / s * Complex.I : ℂ)‖ ≤ 1 + |x| / s := by
      refine (norm_add_le _ _).trans ?_
      simp [abs_of_pos hs]
    refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, ← sq_abs x]; field_simp
  have hPi : Integrable P μ := by
    refine Integrable.mono' (((int_sq h).const_mul _).add ((thirdMoment_integrable h).const_mul _))
      (by rw [hP]; fun_prop) (ae_of_all _ hbound)
  have i1 : Integrable (fun x : ℝ => ((x : ℝ) : ℂ)) μ := (int_id h).ofReal
  have i2 : Integrable (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) μ := (int_sq h).ofReal
  have e : charFun μ s + (∫ x : ℝ, (x * Complex.I) * Complex.exp (s * x * Complex.I) ∂μ) / s =
      ∫ x, P x ∂μ := by
    have e1 : ∀ x : ℝ, P x = (Complex.exp (s * x * Complex.I) +
        (x * Complex.I) * Complex.exp (s * x * Complex.I) / s) -
        ((1 : ℂ) + ((s + 1 / s) * Complex.I) * ((x : ℝ) : ℂ) - ((x ^ 2 : ℝ) : ℂ)) := fun x => by
      rw [hP]; simp only
      push_cast; field_simp
      linear_combination (-(x : ℂ) ^ 2 * s) * Complex.I_sq
    simp_rw [e1]
    have i3 : Integrable (fun x : ℝ => (1 : ℂ) + ((s + 1 / s) * Complex.I) * ((x : ℝ) : ℂ)) μ :=
      (integrable_const _).add (i1.const_mul _)
    have i4 : Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I) +
        (x * Complex.I) * Complex.exp (s * x * Complex.I) / s) μ := hexp.add (hx.div_const _)
    have i5 : Integrable (fun x : ℝ => (1 : ℂ) + ((s + 1 / s) * Complex.I) * ((x : ℝ) : ℂ) -
        ((x ^ 2 : ℝ) : ℂ)) μ := i3.sub i2
    rw [integral_sub i4 i5, integral_add hexp (hx.div_const _),
      integral_sub i3 i2, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, h.mean_zero,
      BerryEsseen.VanBeek.second_moment h,
          charFun_apply_real, integral_div]
    simp
  rw [e]
  refine (norm_integral_le_of_norm_le (((int_sq h).const_mul _).add
    ((thirdMoment_integrable h).const_mul _)) (ae_of_all _ hbound)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add ((int_sq h).const_mul _) ((thirdMoment_integrable h).const_mul _),
    integral_const_mul, integral_const_mul, BerryEsseen.VanBeek.second_moment h, thirdMoment]
  ring

end

/-! ### The cubic certificate for the real part -/

section
open Real Set

/-- an upper bound for `1 - sinc` (equivalently a lower bound for `sinc`) and a lower bound for
`1 - cos` give the cubic inequality -/
private lemma hR_of_cubic {s x : ℝ} (hs : 0 < s) (hx : 0 < x)
    (h : 0 ≤ (7 / 10 * (s * x) - 1 + sin (s * x) / (s * x)) * x ^ 3 -
      21 / 20 * (s * x) * x ^ 2 + (1 - cos (s * x)) * x + 7 / 20 * (s * x)) :
    cos (s * x) - x / s * sin (s * x) ≤
      1 - x ^ 2 + 7 / 10 * s * (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2) := by
  have e : (1 - x ^ 2 + 7 / 10 * s * (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2)) -
      (cos (s * x) - x / s * sin (s * x)) =
      ((7 / 10 * (s * x) - 1 + sin (s * x) / (s * x)) * x ^ 3 -
      21 / 20 * (s * x) * x ^ 2 + (1 - cos (s * x)) * x + 7 / 20 * (s * x)) / x := by
    generalize cos (s * x) = c
    generalize sin (s * x) = d
    field_simp; ring
  have := div_nonneg h hx.le
  linarith

/-- small `y = s x` -/
private lemma cubic_small {y x : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hx : 0 < x) :
    0 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 - 21 / 20 * y * x ^ 2 + (1 - cos y) * x + 7 / 20 * y :=
        by
  have h1 : 1 - y ^ 2 / 6 ≤ sin y / y := by
    rw [le_div_iff₀ hy]; linarith [sin_ge_cubic hy.le]
  have h2 := cos_le_quartic y
  have h0 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy.le hy1 (by norm_num)
  have h3 : y ^ 2 / 2 - y ^ 4 / 24 ≥ 11 / 24 * (y * y) := by linarith [sq y]
  have h4 : (7 / 10 * y - y ^ 2 / 6) * x ^ 3 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : 11 / 24 * (y * y) * x ≤ (1 - cos y) * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx.le
  have p0 : 0 ≤ 7 / 10 * ((x - 1) ^ 2 * (x + 1 / 2)) := by positivity
  have p1 : 0 ≤ (7 / 10 - 1 / 6) * x ^ 3 - 21 / 20 * x ^ 2 + 11 / 24 * x + 7 / 20 := by
    nlinarith [mul_nonneg hx.le (sq_nonneg (x - 1)), sq_nonneg (x - 1)]
  have := mul_nonneg hy.le (add_nonneg (mul_nonneg (sub_nonneg.2 hy1) p0) (mul_nonneg hy.le p1))
  nlinarith

/-- large `y`, using `x ≥ 2y/3` -/
private lemma cubic_large {y x : ℝ} (hy : 21 / 5 ≤ y) (hx : 2 / 3 * y ≤ x) :
    0 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 - 21 / 20 * y * x ^ 2 + (1 - cos y) * x + 7 / 20 * y :=
        by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : -(5 / 21) ≤ sin y / y := by
    rw [le_div_iff₀ hy0]; nlinarith [neg_one_le_sin y]
  have h2 : 0 ≤ (1 - cos y) * x := mul_nonneg (by linarith [cos_le_one y]) hx0.le
  have h3 : (7 / 10 * y - 26 / 21) * x ^ 3 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 : 0 ≤ (7 / 10 * y - 26 / 21) * x - 21 / 20 * y := by nlinarith
  nlinarith [mul_nonneg h4 (sq_nonneg x)]

/-- middle range: certificate at a point `r` -/
private lemma cubic_cert {y x a c r q : ℝ} (hy : 0 < y) (hx : 0 < x) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 7 / 10 * y - 1 + sin y / y) (hc : c * y ≤ 1 - cos y)
    (h1 : 21 / 20 ≤ a * (2 * r - q)) (h2 : a * (r ^ 2 - 2 * r * q) ≤ c)
        (h3 : a * (q * r ^ 2) ≤ 7 / 20)
    (hq : 0 ≤ q) :
    0 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 - 21 / 20 * y * x ^ 2 + (1 - cos y) * x + 7 / 20 * y :=
        by
  have e1 := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ x ^ 3)
  have e2 := mul_le_mul_of_nonneg_right hc hx.le
  have e3 : 0 ≤ a * ((x - r) ^ 2 * (x + q)) := by positivity
  have e4 : 0 ≤ y * (a * ((x - r) ^ 2 * (x + q)) + (a * (2 * r - q) - 21 / 20) * x ^ 2 +
      (c - a * (r ^ 2 - 2 * r * q)) * x + (7 / 20 - a * (q * r ^ 2))) := by
    refine mul_nonneg hy.le ?_
    have := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg x)
    have := mul_nonneg (sub_nonneg.2 h2) hx.le
    linarith
  nlinarith
/-- upper middle range -/
private lemma cubic_mid {y x a c : ℝ} (hy : 0 < y) (hx : 5 / 2 ≤ x) (ha0 : 39 / 100 ≤ a)
    (hc0 : 7 / 20 ≤ c)
    (ha : a * y ≤ 7 / 10 * y - 1 + sin y / y) (hc : c * y ≤ 1 - cos y) :
    0 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 - 21 / 20 * y * x ^ 2 + (1 - cos y) * x + 7 / 20 * y :=
        by
  have hx0 : 0 < x := by linarith
  have e1 : 39 / 100 * y * x ^ 3 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ha0 hy.le).trans ha) (by positivity)
  have e2 : 7 / 20 * y * x ≤ (1 - cos y) * x :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc0 hy.le).trans hc) hx0.le
  have e3 : 0 ≤ y * (39 / 100 * x ^ 3 - 21 / 20 * x ^ 2 + 7 / 20 * x + 7 / 20) := by
    refine mul_nonneg hy.le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sq_nonneg x), mul_nonneg (sub_nonneg.2 hx) hx0.le]
  nlinarith

end

/-! ### The smoothing kernel -/

section
open Real Set MeasureTheory Filter Topology

/-- cotangent part of the kernel -/
private noncomputable def cK (t : ℝ) : ℝ := (1 - t) * (cos (π * t) / sin (π * t)) + 1 / π
private noncomputable def gK (y : ℝ) : ℝ := 2 * ∫ t in (0 : ℝ)..1, cK t * sin (2 * π * y * t)
private noncomputable def kK (y : ℝ) : ℝ := 2 * ∫ t in (0 : ℝ)..1, (1 - t) * cos (2 * π * y * t)

private lemma mul_cos_le_sin {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π) : y * cos y ≤ sin y := by
  rcases lt_or_ge y (π / 2) with h | h
  · have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have := le_tan h0 h
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
    exact this
  · have hc : cos y ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have hs : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi h0 h1
    nlinarith

private lemma sin_pi_mul_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < sin (π * t) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

private lemma cK_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : cK t ≤ 1 / (π * t) := by
  have hs := sin_pi_mul_pos h0 h1
  have h := mul_cos_le_sin (y := π * t) (by positivity) (by nlinarith [pi_pos])
  have h2 : cos (π * t) / sin (π * t) ≤ 1 / (π * t) := by
    rw [div_le_div_iff₀ hs (by positivity)]; linarith
  have h3 : (1 - t) * (cos (π * t) / sin (π * t)) ≤ (1 - t) * (1 / (π * t)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : (1 - t) * (1 / (π * t)) + 1 / π = 1 / (π * t) := by field_simp; ring
  unfold cK; linarith

private lemma cK_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 ≤ cK t := by
  have hs := sin_pi_mul_pos h0 h1
  have h := mul_cos_le_sin (y := π * (1 - t)) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have e1 : π * (1 - t) = π - π * t := by ring
  rw [e1, cos_pi_sub, sin_pi_sub] at h
  have : cK t = (sin (π * t) - (π - π * t) * (-cos (π * t))) / (π * sin (π * t)) := by
    unfold cK
    have hs' := hs.ne'
    generalize sin (π * t) = S at *
    generalize cos (π * t) = C at *
    field_simp; ring
  rw [this]; exact div_nonneg (by linarith) (by positivity)

private lemma measurable_cK : Measurable cK := by unfold cK; fun_prop

private lemma cK_sin_bound {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (y : ℝ) :
    |cK t * sin (2 * π * y * t)| ≤ 2 * |y| := by
  rw [abs_mul, abs_of_nonneg (cK_nonneg h0 h1)]
  have h2 : |sin (2 * π * y * t)| ≤ 2 * π * |y| * t := by
    refine abs_sin_le_abs.trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc cK t * |sin (2 * π * y * t)| ≤ (1 / (π * t)) * (2 * π * |y| * t) :=
        mul_le_mul (cK_le h0 h1) h2 (abs_nonneg _) (by positivity)
    _ = 2 * |y| := by field_simp

private lemma ae_Ioo_of_Ioc {p : ℝ → Prop} (h : ∀ t ∈ Ioo (0 : ℝ) 1, p t) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), p t := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h)

private lemma intervalIntegrable_cK_sin (y : ℝ) :
    IntervalIntegrable (fun t => cK t * sin (2 * π * y * t)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 2 * |y|) (by simp) ?_ ?_
  · exact (measurable_cK.mul (by fun_prop)).aestronglyMeasurable
  · exact ae_Ioo_of_Ioc fun t ht => by simpa using cK_sin_bound ht.1 ht.2 y

private lemma integral_sin_unit {w : ℝ} (hw : w ≠ 0) :
    ∫ t in (0 : ℝ)..1, sin (w * t) = (1 - cos w) / w := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hw, integral_sin]
  simp; field_simp

private lemma integral_tri_cos {w : ℝ} (hw : w ≠ 0) :
    ∫ t in (0 : ℝ)..1, (1 - t) * cos (w * t) = (1 - cos w) / w ^ 2 := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => (1 - t) * sin (w * t) / w - cos (w * t) / w ^ 2) ((1 - t) * cos (w * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => w * t) w t := by simpa using (hasDerivAt_id t).const_mul w
    have h2 := (((hasDerivAt_id t).const_sub 1).mul h1.sin).div_const w
    have h3 := h1.cos.div_const (w ^ 2)
    refine (h2.sub h3).congr_deriv ?_
    simp only [id]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, zero_mul, zero_div, mul_one, mul_zero, sin_zero, cos_zero, sub_zero]
  field_simp; ring

private lemma kK_eq {y : ℝ} (hy : y ≠ 0) : kK y = (1 - cos (2 * π * y)) / (2 * π ^ 2 * y ^ 2) := by
  unfold kK; rw [integral_tri_cos (by positivity)]; field_simp

private lemma cK_trig {t : ℝ} (hs : sin (π * t) ≠ 0) (A : ℝ) :
    cK t * sin (A + π * t) - cK t * sin (A - π * t) =
      ((1 - t) * cos (A + π * t) + (1 - t) * cos (A - π * t)) +
        (1 / π * sin (A + π * t) - 1 / π * sin (A - π * t)) := by
  rw [sin_add, sin_sub, cos_add, cos_sub]
  unfold cK
  generalize sin (π * t) = S at *
  generalize cos (π * t) = C at *
  field_simp; ring

private lemma gK_succ_sub {y : ℝ} (hy : 0 < y) : gK (y + 1) - gK y =
    (1 - cos (2 * π * y)) / (2 * π ^ 2) * (1 / y ^ 2 + 1 / (y + 1) ^ 2 + 2 / (y + 1) - 2 / y) := by
  have hy1 : y + 1 ≠ 0 := by positivity
  have hc : cos (2 * π * (y + 1)) = cos (2 * π * y) := by
    rw [mul_add, mul_one, cos_add_two_pi]
  have key : ∫ t in (0 : ℝ)..1, (cK t * sin (2 * π * (y + 1) * t) - cK t * sin (2 * π * y * t)) =
      ∫ t in (0 : ℝ)..1, (((1 - t) * cos (2 * π * (y + 1) * t) + (1 - t) * cos (2 * π * y * t)) +
        (1 / π * sin (2 * π * (y + 1) * t) - 1 / π * sin (2 * π * y * t))) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    refine ae_Ioo_of_Ioc fun t ht => ?_
    have hs := (sin_pi_mul_pos ht.1 ht.2).ne'
    have h := cK_trig hs (2 * π * y * t + π * t)
    have e1 : 2 * π * y * t + π * t + π * t = 2 * π * (y + 1) * t := by ring
    have e2 : 2 * π * y * t + π * t - π * t = 2 * π * y * t := by ring
    rwa [e1, e2] at h
  have i1 : ∀ w : ℝ, IntervalIntegrable (fun t => (1 - t) * cos (w * t)) volume 0 1 :=
    fun w => by apply Continuous.intervalIntegrable; fun_prop
  have i2 : ∀ w : ℝ, IntervalIntegrable (fun t => 1 / π * sin (w * t)) volume 0 1 :=
    fun w => by apply Continuous.intervalIntegrable; fun_prop
  unfold gK
  rw [← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_cK_sin _)
    (intervalIntegrable_cK_sin _), key, intervalIntegral.integral_add ((i1 _).add (i1 _))
    ((i2 _).sub (i2 _)), intervalIntegral.integral_add (i1 _) (i1 _),
    intervalIntegral.integral_sub (i2 _) (i2 _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_tri_cos (by positivity),
    integral_tri_cos (by positivity), integral_sin_unit (by positivity),
    integral_sin_unit (by positivity), hc]
  field_simp; ring

end

/-! ### The extremal kernel inequality -/

section
open Real Set MeasureTheory Filter Topology
open MathlibExt.Analysis.SineIntegral

private lemma inv_sub_cot_nonneg {y : ℝ} (h0 : 0 < y) (h1 : y < π) : 0 ≤ 1 / y - cos y / sin y := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  rw [sub_nonneg, div_le_div_iff₀ hs h0]
  linarith [mul_cos_le_sin h0.le h1.le]

private lemma inv_sub_cot_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) :
    1 / y - cos y / sin y ≤ π * y / 4 := by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have h2 : 2 / π * y ≤ sin y := mul_le_sin h0.le h1
  have h3 := sin_le h0.le
  have h4 := one_sub_sq_div_two_le_cos (x := y)
  have e : 1 / y - cos y / sin y = (sin y - y * cos y) / (y * sin y) := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h5 : y ≤ π / 2 * sin y := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ π / 2)
    have e2 : π / 2 * (2 / π * y) = y := by field_simp
    linarith
  have h6 : sin y - y * cos y ≤ y ^ 3 / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ y ^ 2 / 2)]

/-- the regular part of the pole -/
private noncomputable def rK (t : ℝ) : ℝ := 1 / (π * t) - cK t

private lemma rK_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 ≤ rK t := by
  unfold rK; linarith [cK_le h0 h1]

private lemma rK_eq {t : ℝ} (h0 : 0 < t) :
    rK t = (1 - t) * (1 / (π * t) - cos (π * t) / sin (π * t)) := by
  unfold rK cK; field_simp; ring

private lemma rK_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : rK t ≤ 2 := by
  have hp := pi_gt_three
  have hp4 := pi_lt_four
  rcases le_or_gt t (1 / 2) with h | h
  · rw [rK_eq h0]
    have h2 := inv_sub_cot_le (y := π * t) (by positivity) (by nlinarith)
    have h3 := inv_sub_cot_nonneg (y := π * t) (by positivity) (by nlinarith)
    have h4 : π * (π * t) / 4 ≤ 2 := by
      have h5 : π * (π * t) ≤ 4 * (4 * (1 / 2)) := by gcongr
      linarith
    have h6 := h2.trans h4
    nlinarith
  · have := cK_nonneg h0 h1
    have h2 : 1 / (π * t) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    unfold rK; linarith

private lemma measurable_rK : Measurable rK := by
  have h : Measurable fun t : ℝ => 1 / (π * t) := by fun_prop
  exact h.sub measurable_cK

private lemma tendsto_integral_rK_sin :
    Tendsto (fun w : ℝ => ∫ t in (0 : ℝ)..1, rK t * sin (w * t)) atTop (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact
    (fun t => Complex.ofReal ((Ioc (0 : ℝ) 1).indicator rK t))
  have h2 : Tendsto (fun w : ℝ => w / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  have h3 := (Complex.continuous_im.tendsto _).comp (h.comp h2)
  have h4 := h3.neg
  simp only [Complex.zero_im, neg_zero] at h4
  refine h4.congr fun w => ?_
  have hint : Integrable (fun v : ℝ => Real.fourierChar (-(v * (w / (2 * π)))) •
      Complex.ofReal ((Ioc (0 : ℝ) 1).indicator rK v)) := by
    have h5 : Integrable (fun v : ℝ => Complex.ofReal ((Ioc (0 : ℝ) 1).indicator rK v)) := by
      have h7 : Integrable ((Ioc (0 : ℝ) 1).indicator rK) := ?_
      · exact h7.ofReal
      rw [integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := 2) (by simp) measurable_rK.aestronglyMeasurable
        (ae_Ioo_of_Ioc fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (rK_nonneg ht.1 ht.2)]; exact rK_le ht.1 ht.2
    refine (h5.norm).mono' ?_ (ae_of_all _ fun v => by simp [Circle.smul_def])
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul h5.aestronglyMeasurable
  simp only [Function.comp]
  have h6 := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at h6
  rw [← h6, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [show ((2 * π * -(v * (w / (2 * π))) : ℝ) : ℂ) * Complex.I =
        ((-(w * v) : ℝ) : ℂ) * Complex.I by
      congr 2; field_simp, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, sin_neg]
    ring
  · simp [indicator_of_notMem hv]

private lemma gK_eq {y : ℝ} (hy : 0 < y) : gK y = 2 / π * sineIntegral (2 * π * y) -
    2 * ∫ t in (0 : ℝ)..1, rK t * sin (2 * π * y * t) := by
  have hc : (2 * π * y) ≠ 0 := by positivity
  have h1 : sineIntegral (2 * π * y) = (2 * π * y) * ∫ t in (0 : ℝ)..1, sinc (2 * π * y * t) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => sinc x) hc]
    simp only [mul_zero, mul_one, smul_eq_mul, sineIntegral]
    field_simp
  have i1 : IntervalIntegrable (fun t => 2 * y * sinc (2 * π * y * t)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have h2 : ∫ t in (0 : ℝ)..1, rK t * sin (2 * π * y * t) =
      ∫ t in (0 : ℝ)..1, (2 * y * sinc (2 * π * y * t) - cK t * sin (2 * π * y * t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    refine ae_Ioo_of_Ioc fun t ht => ?_
    have ht0 := ht.1
    rw [sinc_of_ne_zero (by positivity)]
    unfold rK; field_simp
  rw [h2, intervalIntegral.integral_sub i1 (intervalIntegrable_cK_sin y),
    intervalIntegral.integral_const_mul, h1, gK]
  field_simp; ring

private lemma tendsto_gK : Tendsto gK atTop (𝓝 1) := by
  have h2 : Tendsto (fun y : ℝ => 2 * π * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h := ((tendsto_sineIntegral_atTop.comp h2).const_mul (2 / π)).sub
    ((tendsto_integral_rK_sin.comp h2).const_mul 2)
  have e : 2 / π * (π / 2) - 2 * 0 = 1 := by field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [gK_eq hy]; simp

private lemma nonneg_of_succ_le {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ y, 0 < y → u (y + 1) ≤ u y) {y : ℝ} (hy : 0 < y) : 0 ≤ u y := by
  have h1 : ∀ n : ℕ, u (y + n) ≤ u y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ ih
      have := h (y + n) (by positivity)
      rw [add_assoc] at this
      push_cast; exact this
  have h2 : Tendsto (fun n : ℕ => u (y + n)) atTop (𝓝 0) :=
    hu.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  exact le_of_tendsto' h2 h1

private lemma tendsto_kK : Tendsto kK atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => 1 / π ^ 2 * (y ^ 2)⁻¹) atTop (𝓝 (1 / π ^ 2 * 0)) :=
    ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul _
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [kK_eq hy.ne']; exact div_nonneg (by linarith [cos_le_one (2 * π * y)]) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [kK_eq hy.ne', div_le_iff₀ (by positivity)]
    have : 1 / π ^ 2 * (y ^ 2)⁻¹ * (2 * π ^ 2 * y ^ 2) = 2 := by field_simp
    rw [this]; linarith [neg_one_le_cos (2 * π * y)]

private lemma gK_le_one {y : ℝ} (hy : 0 < y) : gK y ≤ 1 := by
  have h := nonneg_of_succ_le (u := fun y => 1 - gK y)
    (by simpa using tendsto_gK.const_sub 1) (fun y hy => ?_) hy
  · linarith
  · have h1 := gK_succ_sub hy
    have h2 : (1 - cos (2 * π * y)) / (2 * π ^ 2) *
        (1 / y ^ 2 + 1 / (y + 1) ^ 2 + 2 / (y + 1) - 2 / y) =
        (1 - cos (2 * π * y)) / (2 * π ^ 2) * (1 / (y * (y + 1))) ^ 2 := by
      congr 1; field_simp; ring
    have h3 : 0 ≤ (1 - cos (2 * π * y)) / (2 * π ^ 2) * (1 / (y * (y + 1))) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith [cos_le_one (2 * π * y)]) (by positivity)) (by positivity)
    linarith

private lemma one_sub_kK_le_gK {y : ℝ} (hy : 0 < y) : 1 - kK y ≤ gK y := by
  have h := nonneg_of_succ_le (u := fun y => kK y - (1 - gK y))
    (by simpa using tendsto_kK.sub (tendsto_gK.const_sub 1)) (fun y hy => ?_) hy
  · linarith
  · have h1 := gK_succ_sub hy
    have h2 : kK y - kK (y + 1) - (gK (y + 1) - gK y) =
        (1 - cos (2 * π * y)) / (2 * π ^ 2) * (2 / (y * (y + 1) ^ 2)) := by
      rw [h1, kK_eq hy.ne', kK_eq (by positivity), mul_add, mul_one, cos_add_two_pi]
      field_simp; ring
    have h3 : 0 ≤ (1 - cos (2 * π * y)) / (2 * π ^ 2) * (2 / (y * (y + 1) ^ 2)) :=
      mul_nonneg (div_nonneg (by linarith [cos_le_one (2 * π * y)]) (by positivity)) (by positivity)
    linarith

private lemma gK_neg (y : ℝ) : gK (-y) = -gK y := by
  unfold gK; rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show 2 * π * -y * t = -(2 * π * y * t) by ring, sin_neg]; ring

private lemma kK_neg (y : ℝ) : kK (-y) = kK y := by
  unfold kK
  have h : ∀ t : ℝ, (1 - t) * cos (2 * π * -y * t) = (1 - t) * cos (2 * π * y * t) := fun t => by
    rw [show 2 * π * -y * t = -(2 * π * y * t) by ring, cos_neg]
  simp_rw [h]

private lemma gK_zero : gK 0 = 0 := by simp [gK]
private lemma kK_zero : kK 0 = 1 := by
  simp only [kK, mul_zero, zero_mul, cos_zero, mul_one]
  rw [intervalIntegral.integral_sub (by simp) (by simp)]; norm_num

/-- **Extremal kernel inequality.** -/
private lemma indicator_kernel (y : ℝ) :
    |(if y ≤ 0 then (1 : ℝ) else 0) - 1 / 2 + gK y / 2| ≤ kK y / 2 := by
  rcases lt_trichotomy y 0 with h | h | h
  · have h1 := gK_le_one (neg_pos.2 h)
    have h2 := one_sub_kK_le_gK (neg_pos.2 h)
    rw [gK_neg] at h1 h2; rw [kK_neg] at h2
    rw [ite_eq_left h.le, abs_le]; constructor <;> linarith
  · subst h; rw [gK_zero, kK_zero]; norm_num
  · have h1 := gK_le_one h
    have h2 := one_sub_kK_le_gK h
    rw [ite_eq_right (not_le.2 h), abs_le]; constructor <;> linarith

end

/-! ### Smoothing by the kernel -/

section
open Real Set MeasureTheory Filter Topology MathlibExt.Analysis.GilPelaez

/-- rotated characteristic function -/
private noncomputable def Zf (ν : Measure ℝ) (a t : ℝ) : ℂ := Complex.exp
    (-(t * a) * Complex.I) * charFun ν t

private lemma Zf_im (ν : Measure ℝ) [IsProbabilityMeasure ν] (a t : ℝ) :
    (Zf ν a t).im = ∫ y, sin (t * (y - a)) ∂ν := im_cexp_mul_charFun ν t a

private lemma Zf_re (ν : Measure ℝ) [IsProbabilityMeasure ν] (a t : ℝ) :
    (Zf ν a t).re = ∫ y, cos (t * (y - a)) ∂ν := by
  have h : ∀ y : ℝ, Complex.exp (-(t * a) * Complex.I) * Complex.exp (t * y * Complex.I) =
      Complex.exp (↑(t * (y - a)) * Complex.I) := by
    intro y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hint : Integrable (fun y : ℝ => Complex.exp (↑(t * (y - a)) * Complex.I)) ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [Zf, charFun_apply_real, ← integral_const_mul]
  simp_rw [h]
  have := integral_re hint
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  simp_rw [Complex.exp_ofReal_mul_I_re]

private lemma fubini_gK (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => x) ν)
    (T a : ℝ) : ∫ x, gK (T * (x - a) / (2 * π)) ∂ν =
      2 * ∫ t in (0 : ℝ)..1, cK t * (Zf ν a (T * t)).im := by
  have e : ∀ x t : ℝ, 2 * π * (T * (x - a) / (2 * π)) * t = T * t * (x - a) := fun x t => by
    field_simp
  unfold gK
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  simp_rw [Zf_im, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine integral_integral_swap (f := fun x t => cK t * sin (T * t * (x - a))) ?_
  have hb : Integrable (fun x : ℝ => 2 * |T * (x - a) / (2 * π)|) ν := by
    have : Integrable (fun x : ℝ => T * (x - a) / (2 * π)) ν :=
      ((hν.sub (integrable_const a)).const_mul T).div_const _
    exact this.abs.const_mul 2
  refine (hb.mul_prod (integrable_const (1 : ℝ))).mono' ?_ ?_
  · have h1 := measurable_cK
    unfold Function.uncurry
    exact ((h1.comp measurable_snd).mul (by fun_prop)).aestronglyMeasurable
  · have h1 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 :=
      ae_Ioo_of_Ioc fun t ht => ht
    have h2 : ∀ᵐ p ∂(ν.prod (volume.restrict (Ioc (0 : ℝ) 1))), p.2 ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae h1
    filter_upwards [h2] with p hp
    have := cK_sin_bound hp.1 hp.2 (T * (p.1 - a) / (2 * π))
    rw [e] at this
    simpa [Function.uncurry] using this

private lemma fubini_kK (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (T a : ℝ) : ∫ x, kK (T * (x - a) / (2 * π)) ∂ν =
      2 * ∫ t in (0 : ℝ)..1, (1 - t) * (Zf ν a (T * t)).re := by
  have e : ∀ x t : ℝ, 2 * π * (T * (x - a) / (2 * π)) * t = T * t * (x - a) := fun x t => by
    field_simp
  unfold kK
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  simp_rw [Zf_re, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine integral_integral_swap (f := fun x t => (1 - t) * cos (T * t * (x - a))) ?_
  refine (integrable_const (1 : ℝ)).mono' (by unfold Function.uncurry; fun_prop) ?_
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 :=
    ae_Ioo_of_Ioc fun t ht => ht
  have h2 : ∀ᵐ p ∂(ν.prod (volume.restrict (Ioc (0 : ℝ) 1))), p.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae h1
  filter_upwards [h2] with p hp
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
  rw [abs_of_pos (by linarith [hp.2] : 0 < 1 - p.2)]
  nlinarith [abs_cos_le_one (T * p.2 * (p.1 - a)), abs_nonneg (cos (T * p.2 * (p.1 - a))), hp.1,
      hp.2]

private lemma measurable_gK : Measurable gK := by
  unfold gK
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have h1 := measurable_cK
  have : StronglyMeasurable (Function.uncurry fun y t : ℝ => cK t * sin (2 * π * y * t)) :=
    ((h1.comp measurable_snd).mul (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right.measurable).const_mul 2

/-- Smoothing by the extremal kernel. -/
private lemma smoothing_kernel (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => x) ν)
    {T : ℝ} (hT : 0 < T) (a : ℝ) :
    |ν.real (Iic a) - 1 / 2 + ∫ t in (0 : ℝ)..1, cK t * (Zf ν a (T * t)).im| ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (Zf ν a (T * t)).re := by
  set y : ℝ → ℝ := fun x => T * (x - a) / (2 * π) with hy
  have hyle : ∀ x, y x ≤ 0 ↔ x ≤ a := fun x => by
    rw [hy]; simp only
    have hp : 0 < T / (2 * π) := by positivity
    have e : T * (x - a) / (2 * π) = T / (2 * π) * (x - a) := by ring
    rw [e, ← sub_nonpos (a := x)]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have hym : Measurable y := by rw [hy]; fun_prop
  have hkK : Continuous kK := by
    unfold kK
    exact continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) 0 1)
  have hk1 : ∀ y, |kK y| ≤ 2 := fun y => by
    unfold kK
    rw [abs_mul, abs_two]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
      (f := fun t => (1 - t) * cos (2 * π * y * t)) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
        nlinarith [abs_cos_le_one (2 * π * y * t), abs_nonneg (cos (2 * π * y * t)), ht.1, ht.2])
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at this
    linarith
  have ik : Integrable (fun x => kK (y x)) ν :=
    (integrable_const (2 : ℝ)).mono' (hkK.measurable.comp hym).aestronglyMeasurable
      (ae_of_all _ fun x => hk1 _)
  have hg1 : ∀ y, |gK y| ≤ 6 := fun y => by
    have h := indicator_kernel y
    have h2 := hk1 y
    have h3 : 0 ≤ (if y ≤ 0 then (1 : ℝ) else 0) ∧ (if y ≤ 0 then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    generalize (if y ≤ 0 then (1 : ℝ) else 0) = q at *
    rw [abs_le] at *
    constructor <;> linarith [h.1, h.2, h2.1, h2.2, h3.1, h3.2]
  have ig : Integrable (fun x => gK (y x)) ν :=
    (integrable_const (6 : ℝ)).mono' (measurable_gK.comp hym).aestronglyMeasurable
      (ae_of_all _ fun x => hg1 _)
  have ii : Integrable ((Iic a).indicator fun _ => (1 : ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have e1 : ν.real (Iic a) - 1 / 2 + ∫ t in (0 : ℝ)..1, cK t * (Zf ν a (T * t)).im =
      ∫ x, ((Iic a).indicator (fun _ => (1 : ℝ)) x - 1 / 2 + gK (y x) / 2) ∂ν := by
    have i1 : Integrable (fun x => (Iic a).indicator (fun _ => (1 : ℝ)) x - 1 / 2) ν :=
      ii.sub (integrable_const _)
    have e4 : ∫ x, (Iic a).indicator (fun _ => (1 : ℝ)) x ∂ν = ν.real (Iic a) :=
      integral_indicator_one measurableSet_Iic
    have e3 : ∫ x, gK (y x) ∂ν = 2 * ∫ t in (0 : ℝ)..1, cK t * (Zf ν a (T * t)).im :=
      fubini_gK ν hν T a
    rw [integral_add i1 (ig.div_const 2), integral_sub ii (integrable_const _),
      integral_div 2 (fun x => gK (y x)), e3, e4]
    simp
  have e2 : ∫ t in (0 : ℝ)..1, (1 - t) * (Zf ν a (T * t)).re = ∫ x, kK (y x) / 2 ∂ν := by
    have e3 : ∫ x, kK (y x) ∂ν = 2 * ∫ t in (0 : ℝ)..1, (1 - t) * (Zf ν a (T * t)).re :=
      fubini_kK ν T a
    rw [integral_div, e3]; ring
  rw [e1, e2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (ik.div_const 2) (ae_of_all _ fun x => ?_)
  have h := indicator_kernel (y x)
  have : (Iic a).indicator (fun _ => (1 : ℝ)) x = if y x ≤ 0 then (1 : ℝ) else 0 := by
    simp only [indicator_apply, mem_Iic, hyle]
  rw [this]; exact h

end

/-! ### The Gaussian tail -/

section
open Real Set MeasureTheory

/-- rational factor in the upper bound for the exponential integral -/
private noncomputable def rT (z : ℝ) : ℝ := (z ^ 2 + 5 * z + 2) / (z * (z ^ 2 + 6 * z + 6))

private noncomputable def rT' (z : ℝ) : ℝ :=
  ((2 * z + 5) * (z * (z ^ 2 + 6 * z + 6)) - (z ^ 2 + 5 * z + 2) * (3 * z ^ 2 + 12 * z + 6)) /
      (z * (z ^ 2 + 6 * z + 6)) ^ 2

private lemma hasDerivAt_rT {z : ℝ} (hz : 0 < z) : HasDerivAt rT (rT' z) z := by
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + 5 * z + 2) (2 * z + 5) z := by
    refine (((hasDerivAt_pow 2 z).add ((hasDerivAt_id z).const_mul 5)).add_const 2).congr_deriv ?_
    push_cast; ring
  have h2 : HasDerivAt (fun z : ℝ => z * (z ^ 2 + 6 * z + 6)) (3 * z ^ 2 + 12 * z + 6) z := by
    have h3 : HasDerivAt (fun z : ℝ => z ^ 3 + 6 * z ^ 2 + 6 * z) (3 * z ^ 2 + 12 * z + 6) z := by
      refine (((hasDerivAt_pow 3 z).add ((hasDerivAt_pow 2 z).const_mul 6)).add
        ((hasDerivAt_id z).const_mul 6)).congr_deriv ?_
      push_cast; ring
    have e : (fun z : ℝ => z * (z ^ 2 + 6 * z + 6)) = fun z => z ^ 3 + 6 * z ^ 2 + 6 * z := by
      funext z; ring
    rw [e]; exact h3
  exact h1.div h2 (by positivity)

private lemma rT_ineq {z : ℝ} (hz : 0 < z) : 1 / z ≤ rT z - rT' z := by
  unfold rT rT'
  rw [← sub_nonneg]
  have : (z ^ 2 + 5 * z + 2) / (z * (z ^ 2 + 6 * z + 6)) -
    ((2 * z + 5) * (z * (z ^ 2 + 6 * z + 6)) - (z ^ 2 + 5 * z + 2) * (3 * z ^ 2 + 12 * z + 6)) /
      (z * (z ^ 2 + 6 * z + 6)) ^ 2 - 1 / z = 12 / (z * (z ^ 2 + 6 * z + 6)) ^ 2 := by
    field_simp; ring
  rw [this]; positivity

/-- tail of `e^{-T²t²/2}/t` -/
private lemma tail_le {T t0 Y : ℝ} (hT : 0 < T) (h0 : 0 < t0) (hY : t0 ≤ Y) :
    ∫ t in t0..Y, exp (-(T * t) ^ 2 / 2) / t ≤
      exp (-(T * t0) ^ 2 / 2) * rT ((T * t0) ^ 2 / 2) / 2 := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t => -(exp (-(T * t) ^ 2 / 2) * rT ((T * t) ^ 2 / 2) / 2))
      (exp (-(T * t) ^ 2 / 2) * (T ^ 2 * t / 2) * (rT ((T * t) ^ 2 / 2) -
        rT' ((T * t) ^ 2 / 2))) t := by
    intro t ht0
    have h1 : HasDerivAt (fun t : ℝ => (T * t) ^ 2 / 2) (T ^ 2 * t) t := by
      have e : (fun t : ℝ => (T * t) ^ 2 / 2) = fun t => T ^ 2 / 2 * t ^ 2 := by funext t; ring
      rw [e]
      refine ((hasDerivAt_pow 2 t).const_mul (T ^ 2 / 2)).congr_deriv ?_
      push_cast; ring
    have h2 : HasDerivAt (fun t : ℝ => -(T * t) ^ 2 / 2) (-(T ^ 2 * t)) t := by
      have e : (fun t : ℝ => -(T * t) ^ 2 / 2) = fun t => -((T * t) ^ 2 / 2) := by funext t; ring
      rw [e]; exact h1.neg
    have h3 : HasDerivAt (fun t : ℝ => rT ((T * t) ^ 2 / 2)) (rT' ((T * t) ^ 2 / 2) *
        (T ^ 2 * t)) t := by
      have hz : 0 < (T * t) ^ 2 / 2 := by positivity
      exact HasDerivAt.comp (h₂ := rT) t (hasDerivAt_rT hz) h1
    refine (((h2.exp.mul h3).div_const 2).neg).congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun t => -(exp (-(T * t) ^ 2 / 2) * rT ((T * t) ^ 2 / 2) / 2))
      (Icc t0 Y) :=
    fun t ht => (hd t (h0.trans_le ht.1)).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun t => exp (-(T * t) ^ 2 / 2) / t) (Icc t0 Y) := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht =>
        ?_)
    exact (h0.trans_le ht.1).ne'
  have := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hY hcont
    (fun t ht => (hd t (h0.trans ht.1)).hasDerivWithinAt) hint (fun t ht => by
      have ht0 : 0 < t := h0.trans ht.1
      have h1 := rT_ineq (z := (T * t) ^ 2 / 2) (by positivity)
      have h2 : exp (-(T * t) ^ 2 / 2) / t = exp (-(T * t) ^ 2 / 2) * (T ^ 2 * t / 2) *
          (1 / ((T * t) ^ 2 / 2)) := by field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity))
  refine this.trans ?_
  have hY0 : 0 < Y := h0.trans_le hY
  have : 0 ≤ exp (-(T * Y) ^ 2 / 2) * rT ((T * Y) ^ 2 / 2) / 2 := by unfold rT; positivity
  linarith

end

/-! ### Gaussian inversion -/

section
open Real Set MeasureTheory Filter Topology ProbabilityTheory

private lemma abs_re_im_le (z : ℂ) (p q : ℝ) : |p * z.re + q * z.im| ≤ √(p ^ 2 + q ^ 2) * ‖z‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (p * z.im - q * z.re)]

private lemma norm_Zf (ν : Measure ℝ) (a t : ℝ) : ‖Zf ν a t‖ = ‖charFun ν t‖ := by
  rw [Zf, norm_mul]
  have : (-(t * a) * Complex.I : ℂ) = ((-(t * a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_Zf_sub (ν ν' : Measure ℝ) (a t : ℝ) :
    ‖Zf ν a t - Zf ν' a t‖ = ‖charFun ν t - charFun ν' t‖ := by
  rw [Zf, Zf, ← mul_sub, norm_mul]
  have : (-(t * a) * Complex.I : ℂ) = ((-(t * a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma charFun_gauss (t : ℝ) : charFun (gaussianReal 0 1) t = Complex.ofReal
    (exp (-t ^ 2 / 2)) := by
  rw [charFun_gaussianReal]; push_cast; congr 1; ring_nf

section
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

private lemma measurable_Zf (a T : ℝ) : Measurable fun t : ℝ => Zf ν a (T * t) := by
  unfold Zf
  have h : Measurable (charFun ν) := measurable_charFun
  have h2 : Measurable fun t : ℝ => Complex.exp (-(((T * t : ℝ) : ℂ) * a) * Complex.I) := by
    fun_prop
  exact h2.mul (h.comp (by fun_prop))

private lemma abs_Zf_im_le (hν : Integrable (fun x : ℝ => x) ν) (a t : ℝ) :
    |(Zf ν a t).im| ≤ |t| * ∫ y, |y - a| ∂ν := by
  rw [Zf_im, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hν.sub (integrable_const a)).abs.const_mul _)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, ← abs_mul]; exact abs_sin_le_abs

private lemma integrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |f t| ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable
    (ae_Ioo_of_Ioc fun t ht => by simpa using hb t ht)

private lemma int_re (a T : ℝ) :
    IntervalIntegrable (fun t => (1 - t) * (Zf ν a (T * t)).re) volume 0 1 := by
  refine integrable_of_bdd ((by fun_prop : Measurable fun t : ℝ => 1 - t).mul
    (Complex.measurable_re.comp (measurable_Zf ν a T))) (C := 1) fun t ht => ?_
  rw [abs_mul, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
  have h1 := (Complex.abs_re_le_norm (Zf ν a (T * t))).trans
    ((norm_Zf ν a _).le.trans (norm_charFun_le_one _))
  nlinarith [ht.1, ht.2, abs_nonneg (Zf ν a (T * t)).re]

private lemma int_im (hν : Integrable (fun x : ℝ => x) ν) (a T : ℝ) :
    IntervalIntegrable (fun t => cK t * (Zf ν a (T * t)).im) volume 0 1 := by
  refine integrable_of_bdd (measurable_cK.mul (Complex.measurable_im.comp (measurable_Zf ν a T)))
    (C := |T| * ∫ y, |y - a| ∂ν) fun t ht => ?_
  have h0 := ht.1
  rw [abs_mul, abs_of_nonneg (cK_nonneg ht.1 ht.2)]
  have h1 := abs_Zf_im_le ν hν a (T * t)
  rw [abs_mul, abs_of_pos h0] at h1
  have hM : 0 ≤ ∫ y, |y - a| ∂ν := integral_nonneg fun _ => abs_nonneg _
  calc cK t * |(Zf ν a (T * t)).im| ≤ 1 / (π * t) * (|T| * t * ∫ y, |y - a| ∂ν) :=
        mul_le_mul (cK_le ht.1 ht.2) h1 (abs_nonneg _) (by positivity)
    _ = (|T| * ∫ y, |y - a| ∂ν) / π := by field_simp
    _ ≤ _ := div_le_self (by positivity) (by linarith [pi_gt_three])

private lemma int_im_div (hν : Integrable (fun x : ℝ => x) ν) (a T Y : ℝ) (hY : 0 ≤ Y) :
    IntervalIntegrable (fun t => (Zf ν a (T * t)).im / t) volume 0 Y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
  refine Measure.integrableOn_of_bounded (M := |T| * ∫ y, |y - a| ∂ν) (by simp)
    ((Complex.measurable_im.comp (measurable_Zf ν a T)).div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
  have h1 := abs_Zf_im_le ν hν a (T * t)
  rw [abs_mul, abs_of_pos ht.1] at h1
  simp only [Real.norm_eq_abs, abs_div]
  rw [abs_of_pos ht.1, div_le_iff₀ ht.1]; linarith

private lemma int_rK (a T : ℝ) :
    IntervalIntegrable (fun t => rK t * (Zf ν a (T * t)).im) volume 0 1 := by
  refine integrable_of_bdd (measurable_rK.mul (Complex.measurable_im.comp (measurable_Zf ν a T)))
    (C := 2) fun t ht => ?_
  rw [abs_mul, abs_of_nonneg (rK_nonneg ht.1 ht.2)]
  have h1 := (Complex.abs_im_le_norm (Zf ν a (T * t))).trans
    ((norm_Zf ν a _).le.trans (norm_charFun_le_one _))
  nlinarith [rK_le ht.1 ht.2, rK_nonneg ht.1 ht.2, abs_nonneg (Zf ν a (T * t)).im]
end

private lemma gauss_limit {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Tendsto (fun Y => 1 / π * ∫ t in (0 : ℝ)..Y, (Zf (gaussianReal 0 1) a (T * t)).im / t) atTop
      (𝓝 (1 / 2 - (gaussianReal 0 1).real (Iic a))) := by
  have hi : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have h := (MathlibExt.Analysis.GilPelaez.tendsto_gilPelaez hi a).comp
      (tendsto_id.const_mul_atTop hT)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have e1 : ((gaussianReal 0 1).real (Ioi a) + (gaussianReal 0 1).real (Ici a)) / 2 =
      1 - (gaussianReal 0 1).real (Iic a) := by
    have h1 : (gaussianReal 0 1).real (Ici a) = (gaussianReal 0 1).real (Ioi a) :=
      measureReal_congr Ioi_ae_eq_Ici.symm
    have h2 : (gaussianReal 0 1).real (Ioi a) = 1 - (gaussianReal 0 1).real (Iic a) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    rw [h1, h2]; ring
  rw [e1] at h
  have h2 := h.const_add (-(1 / 2))
  have e2 : -(1 / 2) + (1 - (gaussianReal 0 1).real (Iic a)) =
      1 / 2 - (gaussianReal 0 1).real (Iic a) := by ring
  rw [e2] at h2
  refine h2.congr fun Y => ?_
  simp only [Function.comp, id]
  have e3 : ∫ t in (0 : ℝ)..Y, (Zf (gaussianReal 0 1) a (T * t)).im / t =
      ∫ t in (0 : ℝ)..T * Y, (Complex.exp (-(t * a) * Complex.I) *
        charFun (gaussianReal 0 1) t).im / t := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := Y)
      (fun t : ℝ => (Zf (gaussianReal 0 1) a t).im / t) hT.ne'
    rw [mul_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hT.ne', ← intervalIntegral.integral_const_mul]
      at this
    unfold Zf at this ⊢
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  rw [e3]; ring

end

/-! ### The smoothing inequality -/

section
open Real Set MeasureTheory Filter Topology ProbabilityTheory

private noncomputable def k1 (t : ℝ) : ℝ := √((1 - t) ^ 2 + cK t ^ 2)
private noncomputable def k2 (t : ℝ) : ℝ := √((1 - t) ^ 2 + rK t ^ 2)

/-- One-sided smoothing inequality, `σ = ±1`. -/
private lemma smoothing_sided (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : ℝ => x) ν) {T : ℝ} (hT : 0 < T) (a : ℝ) {t0 : ℝ} (h0 : 0 < t0)
    (h1 : t0 < 1) {Th : ℝ} (hTh : 0 < Th) (hThT : Th ≤ T) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ f1 f2 f3 : ℝ → ℝ, IntervalIntegrable f1 volume 0 1 ∧ IntervalIntegrable f2 volume 0 1 ∧
      IntervalIntegrable f3 volume 0 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, |f1 t| ≤ k1 t * ‖charFun ν (T * t) - charFun (gaussianReal 0 1)
          (T * t)‖) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, |f2 t| ≤ k2 t * exp (-(T * t) ^ 2 / 2)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, |f3 t| ≤ k1 t * ‖charFun ν (T * t)‖) ∧
      σ * (ν.real (Iic a) - (gaussianReal 0 1).real (Iic a)) ≤
        (∫ t in (0 : ℝ)..t0, f1 t) + (∫ t in (0 : ℝ)..t0, f2 t) + (∫ t in t0..1, f3 t) +
          1 / π * (exp (-(Th * t0) ^ 2 / 2) * rT ((Th * t0) ^ 2 / 2) / 2) := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  set Z := fun t : ℝ => Zf ν a (T * t) with hZ
  set G := fun t : ℝ => Zf (gaussianReal 0 1) a (T * t) with hG
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have i1 : IntervalIntegrable (fun t => (1 - t) * (Z t).re) volume 0 1 := int_re ν a T
  have i2 : IntervalIntegrable (fun t => cK t * (Z t).im) volume 0 1 := int_im ν hν a T
  have i3 : IntervalIntegrable (fun t => (1 - t) * (G t).re) volume 0 1 := int_re _ a T
  have i4 : IntervalIntegrable (fun t => cK t * (G t).im) volume 0 1 := int_im _ hi a T
  have i5 : IntervalIntegrable (fun t => rK t * (G t).im) volume 0 1 := int_rK _ a T
  set f1 := fun t : ℝ => ((1 - t) * (Z t).re - (1 - t) * (G t).re) -
    σ * (cK t * (Z t).im - cK t * (G t).im) with hf1
  set f2 := fun t : ℝ => (1 - t) * (G t).re + σ * (rK t * (G t).im) with hf2
  set f3 := fun t : ℝ => (1 - t) * (Z t).re - σ * (cK t * (Z t).im) with hf3
  have j1 : IntervalIntegrable f1 volume 0 1 := (i1.sub i3).sub ((i2.sub i4).const_mul σ)
  have j2 : IntervalIntegrable f2 volume 0 1 := i3.add (i5.const_mul σ)
  have j3 : IntervalIntegrable f3 volume 0 1 := i1.sub (i2.const_mul σ)
  have s0 : uIcc (0 : ℝ) t0 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le h0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl h1.le
  have s1 : uIcc t0 (1 : ℝ) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le h1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0.le le_rfl
  refine ⟨f1, f2, f3, j1, j2, j3, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, ?_⟩
  · have h := abs_re_im_le (Z t - G t) (1 - t) (-(σ * cK t))
    have e : f1 t = (1 - t) * (Z t - G t).re + -(σ * cK t) * (Z t - G t).im := by
      rw [hf1, Complex.sub_re, Complex.sub_im]; ring
    rw [e]; refine h.trans (le_of_eq ?_)
    rw [hZ, hG, norm_Zf_sub, k1]; congr 2
    rw [neg_sq, mul_pow, hσ2, one_mul]
  · have h := abs_re_im_le (G t) (1 - t) (σ * rK t)
    have e : f2 t = (1 - t) * (G t).re + (σ * rK t) * (G t).im := by rw [hf2]; ring
    rw [e]; refine h.trans (le_of_eq ?_)
    rw [hG, norm_Zf, BerryEsseen.VanBeek.norm_char_gaussian, k2]; congr 2
    rw [mul_pow, hσ2, one_mul]
  · have h := abs_re_im_le (Z t) (1 - t) (-(σ * cK t))
    have e : f3 t = (1 - t) * (Z t).re + -(σ * cK t) * (Z t).im := by rw [hf3]; ring
    rw [e]; refine h.trans (le_of_eq ?_)
    rw [hZ, norm_Zf, k1]; congr 2
    rw [neg_sq, mul_pow, hσ2, one_mul]
  -- main estimate
  have hS := smoothing_kernel ν hν hT a
  set A := ν.real (Iic a) - 1 / 2 + ∫ t in (0 : ℝ)..1, cK t * (Z t).im with hA
  have hAσ : σ * A ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (Z t).re := by
    refine le_trans ?_ hS
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hσa, one_mul]
  have hlim := ((gauss_limit hT a).const_mul σ).const_add (σ * (ν.real (Iic a) - 1 / 2))
  have e0 : σ * (ν.real (Iic a) - 1 / 2) + σ * (1 / 2 - (gaussianReal 0 1).real (Iic a)) =
      σ * (ν.real (Iic a) - (gaussianReal 0 1).real (Iic a)) := by ring
  rw [e0] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hd := int_im_div (gaussianReal 0 1) hi a T Y hY0
  have s2 : uIcc (0 : ℝ) t0 ⊆ uIcc 0 Y := by
    rw [uIcc_of_le h0.le, uIcc_of_le hY0]; exact Icc_subset_Icc le_rfl (by linarith)
  have s3 : uIcc t0 Y ⊆ uIcc 0 Y := by
    rw [uIcc_of_le (by linarith : t0 ≤ Y), uIcc_of_le hY0]; exact Icc_subset_Icc h0.le le_rfl
  have e1 : ∫ t in (0 : ℝ)..Y, (Zf (gaussianReal 0 1) a (T * t)).im / t =
      (∫ t in (0 : ℝ)..t0, (G t).im / t) + ∫ t in t0..Y, (G t).im / t :=
    (intervalIntegral.integral_add_adjacent_intervals (hd.mono_set s2) (hd.mono_set s3)).symm
  have e2 : (∫ t in (0 : ℝ)..1, (1 - t) * (Z t).re) - σ * ∫ t in (0 : ℝ)..1, cK t * (Z t).im =
      (∫ t in (0 : ℝ)..t0, f3 t) + ∫ t in t0..1, f3 t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (j3.mono_set s0) (j3.mono_set s1), hf3,
      intervalIntegral.integral_sub i1 (i2.const_mul σ), intervalIntegral.integral_const_mul]
  have e3 : (∫ t in (0 : ℝ)..t0, f3 t) + σ * (1 / π * ∫ t in (0 : ℝ)..t0, (G t).im / t) =
      (∫ t in (0 : ℝ)..t0, f1 t) + ∫ t in (0 : ℝ)..t0, f2 t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (j3.mono_set s0)
        (((hd.mono_set s2).const_mul _).const_mul _),
      ← intervalIntegral.integral_add (j1.mono_set s0) (j2.mono_set s0)]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le h0.le] at ht
    have ht0 : t ≠ 0 := ht.1.ne'
    simp only [hf1, hf2, hf3]
    unfold rK
    have e : 1 / π * ((G t).im / t) = 1 / (π * t) * (G t).im := by field_simp
    rw [e]; ring
  have e4 : σ * (1 / π * ∫ t in t0..Y, (G t).im / t) ≤
      1 / π * (exp (-(Th * t0) ^ 2 / 2) * rT ((Th * t0) ^ 2 / 2) / 2) := by
    have h2 : |∫ t in t0..Y, (G t).im / t| ≤ ∫ t in t0..Y, exp (-(Th * t) ^ 2 / 2) / t := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun t ht =>
          ?_) ?_
      · have ht0 : 0 < t := h0.trans ht.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
        refine div_le_div_of_nonneg_right ?_ ht0.le
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [hG, norm_Zf, BerryEsseen.VanBeek.norm_char_gaussian]
        have : Th * t ≤ T * t := mul_le_mul_of_nonneg_right hThT ht0.le
        apply exp_le_exp.2; nlinarith [mul_pos hTh ht0]
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun t ht => ?_)
        rw [uIcc_of_le (by linarith : t0 ≤ Y)] at ht
        exact (h0.trans_le ht.1).ne'
    have h3 := h2.trans (tail_le hTh h0 (by linarith : t0 ≤ Y))
    have h4 : σ * (1 / π * ∫ t in t0..Y, (G t).im / t) =
        1 / π * (σ * ∫ t in t0..Y, (G t).im / t) := by ring
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hσa, one_mul]; exact h3
  rw [e1]
  have e5 : σ * (ν.real (Iic a) - 1 / 2) = σ * A - σ * ∫ t in (0 : ℝ)..1, cK t * (Z t).im := by
    rw [hA]; ring
  rw [e5]
  linarith [mul_add σ (1 / π * ∫ t in (0 : ℝ)..t0, (G t).im / t) (1 / π * ∫ t in t0..Y,
      (G t).im / t),
    mul_add (1 / π) (∫ t in (0 : ℝ)..t0, (G t).im / t) (∫ t in t0..Y, (G t).im / t)]

end

/-! ### Bounds for the kernel -/

section
open Real Set

private lemma sin_ge_septic {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 ≤ sin y := by
  have h := nonneg_of_hasDerivAt (f :=
      fun y => sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
    (f' := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) (by simp)
    (fun x => by
      refine ((hasDerivAt_sin x).sub
          ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub
            ((hasDerivAt_pow 7 x).div_const 5040))).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by linarith [cos_ge_sextic hx]) hy
  linarith

private lemma cos_le_octic {y : ℝ} (hy : 0 ≤ y) :
    cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt
    (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - cos y)
    (f' := fun y => sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)) (by simp)
    (fun x => by
      refine (((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320))).sub (hasDerivAt_cos x)).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by linarith [sin_ge_septic hx]) hy
  linarith

private lemma sq_le_of_half_pi {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) : y ^ 2 ≤ 2468 / 1000 := by
  have := pi_lt_d4; nlinarith

private lemma cot_upper {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) :
    cos y / sin y ≤ 1 / y - (y / 3 + y ^ 3 / 45 + 2 * y ^ 5 / 945) := by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hz := sq_le_of_half_pi h0 h1
  have h2 := cos_le_octic h0.le
  have h3 := sin_ge_septic h0.le
  set z := y ^ 2 with hzdef
  have hz0 : 0 ≤ z := sq_nonneg y
  set P := 1 - z / 3 - z ^ 2 / 45 - 2 * z ^ 3 / 945 with hP
  have hP0 : 0 ≤ P := by
    have : z ^ 2 ≤ 2468 / 1000 * z := by nlinarith
    have : z ^ 3 ≤ (2468 / 1000) ^ 2 * z := by nlinarith
    rw [hP]; nlinarith
  have h4 : y * cos y ≤ sin y * P := by
    have e1 : cos y ≤ 1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720 + z ^ 4 / 40320 := by
      refine h2.trans (le_of_eq ?_); rw [hzdef]; ring
    have e2 : y * (1 - z / 6 + z ^ 2 / 120 - z ^ 3 / 5040) ≤ sin y := by
      refine le_trans (le_of_eq ?_) h3; rw [hzdef]; ring
    have e3 : 1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720 + z ^ 4 / 40320 ≤
        (1 - z / 6 + z ^ 2 / 120 - z ^ 3 / 5040) * P := by
      rw [hP, ← sub_nonneg]
      have : (1 - z / 6 + z ^ 2 / 120 - z ^ 3 / 5040) * (1 - z / 3 - z ^ 2 / 45 - 2 * z ^ 3 / 945) -
          (1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720 + z ^ 4 / 40320) =
          z ^ 4 * (379/1814400 - 1/75600 * z + 1/2381400 * z ^ 2) := by ring
      rw [this]
      refine mul_nonneg (by positivity) ?_
      nlinarith [sq_nonneg z]
    calc y * cos y ≤ y * ((1 - z / 6 + z ^ 2 / 120 - z ^ 3 / 5040) * P) :=
          mul_le_mul_of_nonneg_left (e1.trans e3) h0.le
      _ = y * (1 - z / 6 + z ^ 2 / 120 - z ^ 3 / 5040) * P := by ring
      _ ≤ sin y * P := mul_le_mul_of_nonneg_right e2 hP0
  have e : 1 / y - (y / 3 + y ^ 3 / 45 + 2 * y ^ 5 / 945) = P / y := by
    rw [hP, hzdef]; field_simp; ring
  rw [e, div_le_div_iff₀ hs h0]; linarith

private lemma cot_lower' {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) :
    1 / y - (y / 3 + y ^ 3 / 30) ≤ cos y / sin y := by
  have hs : 0 < sin y := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1
  have hz := sq_le_of_half_pi h0 h1
  have h2 := cos_ge_sextic h0.le
  have h3 := sin_le_quintic h0.le
  set z := y ^ 2 with hzdef
  have hz0 : 0 ≤ z := sq_nonneg y
  set P := 1 - z / 3 - z ^ 2 / 30 with hP
  have h4 : sin y * P ≤ y * cos y := by
    rcases le_or_gt P 0 with hP0 | hP0
    · exact (mul_nonpos_of_nonneg_of_nonpos hs.le hP0).trans (mul_nonneg h0.le hc)
    · have e1 : 1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720 ≤ cos y := by
        refine le_trans (le_of_eq ?_) h2; rw [hzdef]; ring
      have e2 : sin y ≤ y * (1 - z / 6 + z ^ 2 / 120) := by
        refine h3.trans (le_of_eq ?_); rw [hzdef]; ring
      have e3 : (1 - z / 6 + z ^ 2 / 120) * P ≤ 1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720 := by
        rw [hP, ← sub_nonneg]
        have : (1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720) - (1 - z / 6 + z ^ 2 / 120) *
            (1 - z / 3 - z ^ 2 / 30) = z ^ 2 * (1/90 - 1/240 * z + 1/3600 * z ^ 2) := by ring
        rw [this]
        exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg z])
      calc sin y * P ≤ y * (1 - z / 6 + z ^ 2 / 120) * P := mul_le_mul_of_nonneg_right e2 hP0.le
        _ = y * ((1 - z / 6 + z ^ 2 / 120) * P) := by ring
        _ ≤ y * cos y := mul_le_mul_of_nonneg_left (e3.trans e1) h0.le
  have e : 1 / y - (y / 3 + y ^ 3 / 30) = P / y := by rw [hP, hzdef]; field_simp; ring
  rw [e, div_le_div_iff₀ h0 hs]; linarith

private lemma cK_upper_left {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) :
    cK t ≤ 1 / (π * t) - (1 - t) * (π * t / 3 + (π * t) ^ 3 / 45 + 2 * (π * t) ^ 5 / 945) := by
  have h := cot_upper (y := π * t) (by positivity) (by nlinarith [pi_pos])
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 - t)
  have e : (1 - t) * (1 / (π * t)) + 1 / π = 1 / (π * t) := by field_simp; ring
  unfold cK; linarith

private lemma cK_upper_right {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 1) :
    cK t ≤ (1 - t) * (π * (1 - t) / 3 + (π * (1 - t)) ^ 3 / 30) := by
  have h := cot_lower' (y := π * (1 - t)) (mul_pos pi_pos (by linarith)) (by nlinarith [pi_pos])
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 - t)
  have e0 : π * (1 - t) = π - π * t := by ring
  have e1 : cos (π * (1 - t)) / sin (π * (1 - t)) = -(cos (π * t) / sin (π * t)) := by
    rw [e0, cos_pi_sub, sin_pi_sub, neg_div]
  rw [e1] at h2
  have h3 : (1 - t) * (1 / (π * (1 - t))) = 1 / π := by
    have : 1 - t ≠ 0 := by linarith
    field_simp
  unfold cK; linarith

private lemma cK_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) : cK t ≤ cK s := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt cK
      (-(sin (π * x) * cos (π * x) + π * (1 - x)) / sin (π * x) ^ 2) x := fun x hx => by
    have hsx := (sin_pi_mul_pos hx.1 hx.2).ne'
    have h1 : HasDerivAt (fun x : ℝ => π * x) π x := by simpa using (hasDerivAt_id x).const_mul π
    have h2 := (((hasDerivAt_id x).const_sub 1).mul (h1.cos.div h1.sin hsx)).add_const (1 / π)
    refine h2.congr_deriv ?_
    have := sin_sq_add_cos_sq (π * x)
    simp only [id, Pi.div_apply]
    clear h2
    generalize sin (π * x) = S at *
    generalize cos (π * x) = C at *
    field_simp
    linear_combination (-(1 - x) * π) * this
  have hanti : AntitoneOn cK (Ioo 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by simpa using hx)).hasDerivWithinAt) (fun x hx => ?_)
    rw [interior_Ioo] at hx
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hu : 0 ≤ π * (1 - x) := mul_nonneg pi_pos.le (by linarith [hx.2])
    have h1 : sin (π * x) = sin (π * (1 - x)) := by
      rw [show π * (1 - x) = π - π * x by ring, sin_pi_sub]
    have h2 : sin (π * x) ≤ π * (1 - x) := by rw [h1]; exact sin_le hu
    have h3 : 0 < sin (π * x) := sin_pi_mul_pos hx.1 hx.2
    nlinarith [neg_one_le_cos (π * x)]
  exact hanti ⟨hs, hst.trans_lt ht⟩ ⟨hs.trans_le hst, ht⟩ hst

private lemma k1_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) : k1 t ≤ k1 s := by
  unfold k1
  refine Real.sqrt_le_sqrt ?_
  have h1 := cK_antitone hs hst ht
  have h2 := cK_nonneg (hs.trans_le hst) ht
  nlinarith

private lemma k1_small {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 100) : k1 t ≤ 103 / 100 / (π * t) := by
  have h2 := cK_le h0 (by linarith : t < 1)
  have h3 := cK_nonneg h0 (by linarith : t < 1)
  have hp : 0 < π * t := by positivity
  have hp1 : π * t ≤ 1 / 25 := by nlinarith [pi_lt_four, pi_pos]
  unfold k1
  rw [Real.sqrt_le_left (by positivity)]
  have h4 : cK t ^ 2 ≤ (1 / (π * t)) ^ 2 := by nlinarith
  have h5 : 1 ≤ 1 / 625 * (1 / (π * t)) ^ 2 := by
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
  have e : (103 / 100 / (π * t)) ^ 2 = (103 / 100) ^ 2 * (1 / (π * t)) ^ 2 := by
    rw [div_pow, one_div_pow]; ring
  rw [e]; nlinarith

/-- decreasing majorant of `k2` on `(0, 1 / 2]` -/
private noncomputable def pU (t : ℝ) : ℝ :=
  (1 - t) * (1 + (3141593 / 1000000 * t / 3 + (3141593 / 1000000 * t) ^ 3 / 30) ^ 2 / 2)

private lemma k2_le_pU {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : k2 t ≤ pU t := by
  have hp := pi_lt_d6
  have h2 := cot_lower' (y := π * t) (by positivity) (by nlinarith [pi_pos])
  have h3 := rK_nonneg h0 (by linarith : t < 1)
  have h4 := rK_eq h0
  have ht1 : 0 ≤ 1 - t := by linarith
  set q := 3141593 / 1000000 * t / 3 + (3141593 / 1000000 * t) ^ 3 / 30 with hq
  have hyt : π * t ≤ 3141593 / 1000000 * t := by nlinarith
  have h5 : π * t / 3 + (π * t) ^ 3 / 30 ≤ q := by rw [hq]; gcongr
  have hq0 : 0 ≤ q := by positivity
  have h6 : rK t ≤ (1 - t) * q := by
    rw [h4]; exact mul_le_mul_of_nonneg_left (by linarith) ht1
  unfold k2 pU
  rw [Real.sqrt_le_left (by positivity)]
  have h7 : rK t ^ 2 ≤ ((1 - t) * q) ^ 2 := by nlinarith
  rw [← hq]
  nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sq_nonneg (q ^ 2))]

private lemma pU_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) : pU t ≤ pU s := by
  unfold pU
  set P : ℝ := 3141593 / 1000000 with hP
  have hq : ∀ x : ℝ, P * x / 3 + (P * x) ^ 3 / 30 = x * (P / 3 + P ^ 3 / 30 * x ^ 2) :=
      fun x => by ring
  rw [hq, hq]
  have ht0 : 0 ≤ t := hs.trans hst
  set A := P / 3 with hA
  set B := P ^ 3 / 30 with hB
  have hA1 : 0 ≤ A ∧ A ≤ 21 / 20 := by rw [hA, hP]; constructor <;> norm_num
  have hB1 : 0 ≤ B ∧ B ≤ 26 / 25 := by rw [hB, hP]; constructor <;> norm_num
  have qs0 : 0 ≤ s * (A + B * s ^ 2) :=
      mul_nonneg hs (by nlinarith [hA1.1, mul_nonneg hB1.1 (sq_nonneg s)])
  have hle : t * (A + B * t ^ 2) - s * (A + B * s ^ 2) ≤ (t - s) * (37 / 20) := by
    have h3 : t ^ 2 + t * s + s ^ 2 ≤ 3 / 4 := by nlinarith
    have e : t * (A + B * t ^ 2) - s * (A + B * s ^ 2) =
        (t - s) * (A + B * (t ^ 2 + t * s + s ^ 2)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst)
    nlinarith [hA1.2, hB1.1, hB1.2, mul_le_mul hB1.2 h3 (by positivity) (by norm_num)]
  have hqt : t * (A + B * t ^ 2) ≤ t * (33 / 25) := by
    refine mul_le_mul_of_nonneg_left ?_ ht0
    have : t ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [hA1.2, mul_le_mul hB1.2 this (sq_nonneg t) (by norm_num)]
  have hqst : s * (A + B * s ^ 2) ≤ t * (A + B * t ^ 2) := by
    have : s ^ 2 ≤ t ^ 2 := by nlinarith
    exact mul_le_mul hst (by nlinarith [mul_le_mul_of_nonneg_left this hB1.1])
      (by nlinarith [hA1.1, mul_nonneg hB1.1 (sq_nonneg s)]) ht0
  set Q := t * (A + B * t ^ 2)
  set q := s * (A + B * s ^ 2)
  have h1 : Q ^ 2 - q ^ 2 ≤ (t - s) * (37 / 20) * (2 * (t * (33 / 25))) := by
    have : Q ^ 2 - q ^ 2 = (Q - q) * (Q + q) := by ring
    rw [this]
    refine mul_le_mul hle (by linarith) (by linarith) (mul_nonneg (sub_nonneg.2 hst) (by norm_num))
  have h2 : (1 - t) * (Q ^ 2 - q ^ 2) ≤ 2 * (t - s) := by
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - t)
    refine h3.trans ?_
    have h4 : (1 - t) * t ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hst)]
  nlinarith [mul_nonneg (sub_nonneg.2 hst) (sq_nonneg q)]

end

/-! ### Sums over cells -/

section
open Real Set MeasureTheory

private lemma integral_cells {f : ℝ → ℝ} {c : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hf : IntervalIntegrable f volume 0 1) {k0 k1 : ℕ} (h01 : k0 ≤ k1) (h1 : k1 ≤ N)
    (hb : ∀ i, k0 ≤ i → i < k1 → ∀ t ∈ Set.Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N), f t ≤ c i) :
    ∫ t in ((k0 : ℝ) / N)..((k1 : ℝ) / N), f t ≤ (∑ i ∈ Finset.Ico k0 k1, c i) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : ∀ {a b : ℕ}, a ≤ N → b ≤ N → uIcc ((a : ℝ) / N) ((b : ℝ) / N) ⊆ uIcc 0 1 := by
    intro a b ha hb
    refine uIcc_subset_uIcc ?_ ?_ <;>
    · rw [uIcc_of_le zero_le_one]
      constructor
      · positivity
      · rw [div_le_one hN']; exact_mod_cast ‹_›
  induction k1, h01 using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have ih' := ih (by omega) (fun i hi1 hi2 => hb i hi1 (by omega))
    rw [Finset.sum_Ico_succ_top hk, add_div,
      ← intervalIntegral.integral_add_adjacent_intervals (hf.mono_set (hsub (by omega) (by omega)))
        (hf.mono_set (hsub (a := k) (by omega) h1))]
    refine add_le_add ih' ?_
    have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by gcongr; omega
    have h2 : ∫ t in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), f t ≤
        ∫ _ in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), c k := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hle
        (hf.mono_set (hsub (a := k) (by omega) h1)) (by simp) fun t ht => ?_
      exact hb k hk (by omega) t (by push_cast at ht; exact ht)
    refine h2.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring

/-- trapezoid bound for the Gaussian -/
private lemma gauss_trapezoid (T p : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ t in p..p + h, exp (-(T * t) ^ 2 / 2) ≤
      h * (exp (-(T * p) ^ 2 / 2) + exp (-(T * (p + h)) ^ 2 / 2)) / 2 + T ^ 2 * h ^ 3 / 12 := by
  set g : ℝ → ℝ := fun t => exp (-(T * t) ^ 2 / 2) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hs : ∀ x : ℝ, HasDerivAt (fun d : ℝ => p + d) 1 x := fun x => (hasDerivAt_id x).const_add p
  have hg0 : ∀ t, HasDerivAt g (-(T ^ 2 * t) * g t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -(T * t) ^ 2 / 2) (-(T ^ 2 * t)) t := by
      have e : (fun t : ℝ => -(T * t) ^ 2 / 2) = fun t => -T ^ 2 / 2 * t ^ 2 := by funext t; ring
      rw [e]; refine ((hasDerivAt_pow 2 t).const_mul (-T ^ 2 / 2)).congr_deriv ?_
      push_cast; ring
    refine h1.exp.congr_deriv ?_; rw [hg]; ring
  have hgd : ∀ x : ℝ, HasDerivAt (fun d => g (p + d)) (-(T ^ 2 * (p + x)) * g (p + x)) x :=
      fun x => by
    exact (hg0 (p + x)).comp_const_add p x
  have hgpos : ∀ t, 0 < g t := fun t => exp_pos _
  have hg1 : ∀ t, g t ≤ 1 := fun t => by
    rw [hg]; simp only; rw [exp_le_one_iff]; nlinarith [sq_nonneg (T * t)]
  -- first derivative of the gap
  have hF' : ∀ d : ℝ, 0 ≤ d → 0 ≤ (g p + g (p + d)) / 2 + d * (-(T ^ 2 * (p + d)) * g (p + d)) / 2 +
      T ^ 2 * d ^ 2 / 4 - g (p + d) := fun d hd => by
    refine nonneg_of_hasDerivAt (f := fun d => (g p + g (p + d)) / 2 +
      d * (-(T ^ 2 * (p + d)) * g (p + d)) / 2 + T ^ 2 * d ^ 2 / 4 - g (p + d))
      (f' := fun d => d / 2 * ((T ^ 2 * (p + d)) ^ 2 * g (p + d) - T ^ 2 * g (p + d) + T ^ 2))
      (by simp) (fun x => ?_) (fun x hx => ?_) hd
    · have h1 := hgd x
      have h2 : HasDerivAt (fun d : ℝ => -(T ^ 2 * (p + d))) (-(T ^ 2 * 1)) x :=
        ((hs x).const_mul (T ^ 2)).neg
      have h3 := (((h1.const_add (g p)).div_const 2).add
        (((hasDerivAt_id x).mul (h2.mul h1)).div_const 2)).add
        (((hasDerivAt_pow 2 x).const_mul (T ^ 2)).div_const 4)
      refine (h3.sub h1).congr_deriv ?_
      simp only [id, Pi.mul_apply]; push_cast; ring
    · refine mul_nonneg (by linarith) ?_
      nlinarith [mul_nonneg (sq_nonneg (T ^ 2 * (p + x))) (hgpos (p + x)).le,
        mul_le_mul_of_nonneg_left (hg1 (p + x)) (sq_nonneg T)]
  have hF := nonneg_of_hasDerivAt (f := fun d => d * (g p + g (p + d)) / 2 + T ^ 2 * d ^ 3 / 12 -
      ∫ t in p..p + d, g t)
    (f' := fun d => (g p + g (p + d)) / 2 + d * (-(T ^ 2 * (p + d)) * g (p + d)) / 2 +
      T ^ 2 * d ^ 2 / 4 - g (p + d)) (by simp) (fun x => by
        have h1 := hgd x
        have h2 : HasDerivAt (fun d => ∫ t in p..p + d, g t) (g (p + x)) x := by
          have h3 : HasDerivAt (fun q => ∫ t in p..q, g t) (g (p + x)) (p + x) :=
            intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
              hgc.stronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
          exact h3.comp_const_add p x
        refine (((((hasDerivAt_id x).mul (h1.const_add (g p))).div_const 2).add
          (((hasDerivAt_pow 3 x).const_mul (T ^ 2)).div_const 12)).sub h2).congr_deriv ?_
        simp only [id]; push_cast; ring) hF' hh
  linarith

private lemma continuous_pU : Continuous pU := by unfold pU; fun_prop

private lemma pU_nonneg {t : ℝ} (h0 : t ≤ 1) : 0 ≤ pU t := by
  unfold pU; exact mul_nonneg (by linarith) (by positivity)

end

/-! ### The Gaussian part -/

section
open Real Set MeasureTheory

/-- scaling argument for the Gaussian part -/
private lemma gauss_part {T Tl : ℝ} (hT : 0 < T) (hTl : T ≤ Tl) {N k : ℕ} (hN : 0 < N)
    (hk : 2 * k ≤ N)
    {G : ℕ → ℝ}
        (hG : ∀ i < k, (exp (-(Tl * (i / N)) ^ 2 / 2) + exp (-(Tl * ((i + 1) / N)) ^ 2 / 2)) / 2 +
      Tl ^ 2 / (12 * N ^ 2) ≤ G i) :
    ∫ t in (0 : ℝ)..((k : ℝ) / N), pU t * exp (-(T * t) ^ 2 / 2) ≤
      Tl / T * ((∑ i ∈ Finset.Ico 0 k, pU (i / N) * G i) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hTl0 : 0 < Tl := hT.trans_le hTl
  obtain ⟨l, hl⟩ : ∃ l, l = Tl / T := ⟨_, rfl⟩
  rw [← hl]
  have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ hT]; linarith
  have hl0 : 0 < l := by linarith
  have hTe : T * l = Tl := by rw [hl]; field_simp
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = (k : ℝ) / N := ⟨_, rfl⟩
  rw [← ht0]
  have ht00 : 0 ≤ t0 := by rw [ht0]; positivity
  have ht01 : t0 ≤ 1 / 2 := by
    rw [ht0, div_le_iff₀ hN']; have : (2 * k : ℝ) ≤ N := by exact_mod_cast hk
    linarith
  have hc : Continuous fun t : ℝ => pU t * exp (-(T * t) ^ 2 / 2) := continuous_pU.mul (by fun_prop)
  have hc2 : Continuous fun t : ℝ => pU t * exp (-(Tl * t) ^ 2 / 2) :=
      continuous_pU.mul (by fun_prop)
  have hc3 : Continuous fun t : ℝ => pU (l * t) * exp (-(Tl * t) ^ 2 / 2) :=
    (continuous_pU.comp (by fun_prop)).mul (by fun_prop)
  have e1 : ∫ t in (0 : ℝ)..t0, pU t * exp (-(T * t) ^ 2 / 2) =
      l * ∫ t in (0 : ℝ)..t0 / l, pU (l * t) * exp (-(Tl * t) ^ 2 / 2) := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := t0 / l)
      (fun t => pU t * exp (-(T * t) ^ 2 / 2)) hl0.ne'
    have e5 : l * (t0 / l) = t0 := by field_simp
    rw [mul_zero, e5, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hl0.ne'] at this
    rw [← this]
    refine congrArg (fun z => l * z) (intervalIntegral.integral_congr fun t _ => ?_)
    have e : T * (l * t) = Tl * t := by rw [← mul_assoc, hTe]
    exact congrArg (fun z => pU (l * t) * exp (-z ^ 2 / 2)) e
  have hdl : t0 / l ≤ t0 := div_le_self ht00 hl1
  have e2 : ∫ t in (0 : ℝ)..t0 / l, pU (l * t) * exp (-(Tl * t) ^ 2 / 2) ≤
      ∫ t in (0 : ℝ)..t0 / l, pU t * exp (-(Tl * t) ^ 2 / 2) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hc3.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun t ht => ?_
    refine mul_le_mul_of_nonneg_right (pU_antitone ht.1 (by nlinarith [ht.1]) ?_) (exp_pos _).le
    have := ht.2; rw [le_div_iff₀ hl0] at this; linarith
  have e3 : ∫ t in (0 : ℝ)..t0 / l, pU t * exp (-(Tl * t) ^ 2 / 2) ≤
      ∫ t in (0 : ℝ)..t0, pU t * exp (-(Tl * t) ^ 2 / 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable 0 (t0 / l))
      (hc2.intervalIntegrable (t0 / l) t0)]
    have : 0 ≤ ∫ t in t0 / l..t0, pU t * exp (-(Tl * t) ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hdl fun t ht =>
        mul_nonneg (pU_nonneg (by linarith [ht.2])) (exp_pos _).le
    linarith
  have e4 : ∀ m : ℕ, m ≤ k → ∫ t in (0 : ℝ)..((m : ℝ) / N), pU t * exp (-(Tl * t) ^ 2 / 2) ≤
      (∑ i ∈ Finset.Ico 0 m, pU (i / N) * G i) / N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hmk : ((m + 1 : ℕ) : ℝ) / N ≤ 1 / 2 := by
        refine le_trans ?_ ht01; rw [ht0]; gcongr
      have hm1 : (m : ℝ) / N ≤ ((m + 1 : ℕ) : ℝ) / N := by gcongr; omega
      rw [Finset.sum_Ico_succ_top (Nat.zero_le _), add_div,
        ← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable 0 ((m : ℝ) / N))
          (hc2.intervalIntegrable ((m : ℝ) / N) _)]
      refine add_le_add (ih (by omega)) ?_
      have h1 : ∫ t in ((m : ℝ) / N)..(((m + 1 : ℕ) : ℝ) / N), pU t * exp (-(Tl * t) ^ 2 / 2) ≤
          ∫ t in ((m : ℝ) / N)..(((m + 1 : ℕ) : ℝ) / N), pU (m / N) * exp (-(Tl * t) ^ 2 / 2) := by
        refine intervalIntegral.integral_mono_on hm1 (hc2.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
        exact mul_le_mul_of_nonneg_right (pU_antitone (by positivity) ht.1 (ht.2.trans hmk))
            (exp_pos _).le
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pU_nonneg (by linarith))
      have h2 := gauss_trapezoid Tl ((m : ℝ) / N) (h := 1 / N) (by positivity)
      have h3 : ((m + 1 : ℕ) : ℝ) / N = m / N + 1 / N := by push_cast; ring
      have h4 := div_le_div_of_nonneg_right (hG m (by omega)) hN'.le
      rw [h3]; refine h2.trans (le_trans (le_of_eq ?_) h4)
      rw [show ((m : ℝ) + 1) / N = m / N + 1 / N by ring]; field_simp
  rw [e1]
  exact mul_le_mul_of_nonneg_left ((e2.trans e3).trans (ht0 ▸ e4 k le_rfl)) hl0.le

end

/-! ### Recursion for the difference with the Gaussian -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- One step of the recursion for `|f(x/r)^n - e^{-x²/2}|`. -/
private lemma diff_step (h : IsStandardizedLaw μ) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrn : r ^ 2 = n) {p x m α γ e0 : ℝ} (hp : 0 ≤ p) (hpx : p ≤ x) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ)
    (hmod : ∀ u ∈ Ioo p x, ‖charFun μ (u / r)‖ ^ (n - 1) ≤ m)
    (hQ : ∀ u ∈ Ioo p x, ‖charFun μ (u / r) + (∫ y : ℝ, (y * Complex.I) *
        Complex.exp ((u / r : ℝ) * y * Complex.I) ∂μ) / (u / r : ℝ)‖ ≤ (u / r) * (α + γ * u ^ 2))
    (h0 : ‖charFun μ (p / r) ^ n - Complex.ofReal (exp (-p ^ 2 / 2))‖ ≤ e0) :
    ‖charFun μ (x / r) ^ n - Complex.ofReal (exp (-x ^ 2 / 2))‖ ≤
      exp (-(x ^ 2 - p ^ 2) / 2) * e0 +
        m / r * (α * (x ^ 3 - p ^ 3) / 3 + γ * (x ^ 5 - p ^ 5) / 5) := by
  have hE : ∀ z : ℝ, exp (z ^ 2 / 2) * exp (-z ^ 2 / 2) = 1 := fun z => by
    rw [← exp_add]; simp; ring_nf
  have key : ∀ z : ℝ, ‖charFun μ (z / r) ^ n - Complex.ofReal (exp (-z ^ 2 / 2))‖ =
      exp (-z ^ 2 / 2) * ‖Psi μ n r z - 1‖ := fun z => by
    have e : charFun μ (z / r) ^ n - Complex.ofReal (exp (-z ^ 2 / 2)) =
        Complex.ofReal (exp (-z ^ 2 / 2)) * (Psi μ n r z - 1) := by
      unfold Psi
      have := hE z
      have h2 : (Complex.ofReal (exp (-z ^ 2 / 2))) * Complex.ofReal (exp (z ^ 2 / 2)) = 1 := by
        rw [← Complex.ofReal_mul, mul_comm, this, Complex.ofReal_one]
      linear_combination (-charFun μ (z / r) ^ n) * h2
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rcases eq_or_lt_of_le hpx with rfl | hlt
  · simpa using h0
  have hcont : Continuous (Psi μ n r) := by
    unfold Psi
    have hP := h.probability
    have : Continuous (charFun μ) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_charFun_std h s).continuousAt
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul ((this.comp (by fun_prop)).pow n)
  -- estimate of the increment
  have hinc : ‖Psi μ n r x - Psi μ n r p‖ ≤ exp (x ^ 2 / 2) *
      (m / r * (α * (x ^ 3 - p ^ 3) / 3 + γ * (x ^ 5 - p ^ 5) / 5)) := by
    have hB : ∀ u : ℝ, HasDerivAt (fun u => exp (x ^ 2 / 2) *
        (m / r * (α * (u ^ 3 - p ^ 3) / 3 + γ * (u ^ 5 - p ^ 5) / 5)))
        (exp (x ^ 2 / 2) * (m / r * (α * u ^ 2 + γ * u ^ 4))) u := fun u => by
      refine (((((((hasDerivAt_pow 3 u).sub_const (p ^ 3)).const_mul α).div_const 3).add
        ((((hasDerivAt_pow 5 u).sub_const (p ^ 5)).const_mul γ).div_const 5)).const_mul
            (m / r)).const_mul
        (exp (x ^ 2 / 2))).congr_deriv ?_
      push_cast; ring
    -- work on `[p', x]` and let `p' → p`
    have hstep : ∀ p' ∈ Ioo p x, ‖Psi μ n r x - Psi μ n r p'‖ ≤ exp (x ^ 2 / 2) *
        (m / r * (α * (x ^ 3 - p ^ 3) / 3 + γ * (x ^ 5 - p ^ 5) / 5)) := fun p' hp' => by
      have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := p') (b := x)
        (f := fun u => Psi μ n r u - Psi μ n r p')
        (f' := fun u => Complex.ofReal (exp (u ^ 2 / 2) * u) * charFun μ (u / r) ^ (n - 1) *
          (charFun μ (u / r) + (∫ y : ℝ, (y * Complex.I) *
            Complex.exp ((u / r : ℝ) * y * Complex.I) ∂μ) / (u / r : ℝ)))
        (hcont.sub continuous_const).continuousOn
        (fun u hu => ((hasDerivAt_Psi h hn hr hrn (hp.trans_lt (hp'.1.trans_le hu.1))).sub_const
          _).hasDerivWithinAt)
        (B := fun u => exp (x ^ 2 / 2) *
          (m / r * (α * (u ^ 3 - p ^ 3) / 3 + γ * (u ^ 5 - p ^ 5) / 5)))
        (B' := fun u => exp (x ^ 2 / 2) * (m / r * (α * u ^ 2 + γ * u ^ 4)))
        (by
          rw [sub_self, norm_zero]
          have a1 : p ^ 3 ≤ p' ^ 3 := pow_le_pow_left₀ hp hp'.1.le 3
          have a2 : p ^ 5 ≤ p' ^ 5 := pow_le_pow_left₀ hp hp'.1.le 5
          have b1 := mul_nonneg hα (sub_nonneg.2 a1)
          have b2 := mul_nonneg hγ (sub_nonneg.2 a2)
          positivity)
        hB (fun u hu => by
          have hu0 : 0 < u := hp.trans_lt (hp'.1.trans_le hu.1)
          have hmem : u ∈ Ioo p x := ⟨hp'.1.trans_le hu.1, hu.2⟩
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (mul_pos (exp_pos _) hu0)]
          have hexp : exp (u ^ 2 / 2) ≤ exp (x ^ 2 / 2) := by
            apply exp_le_exp.2; have := hu.2; nlinarith
          calc exp (u ^ 2 / 2) * u * ‖charFun μ (u / r)‖ ^ (n - 1) * _
              ≤ exp (x ^ 2 / 2) * u * m * ((u / r) * (α + γ * u ^ 2)) := by
                refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hexp hu0.le)
                  (hmod u hmem) (by positivity) (by positivity)) (hQ u hmem) (norm_nonneg _)
                  (by positivity)
            _ = _ := by field_simp)
      exact h1 (right_mem_Icc.2 hp'.2.le)
    have hlim : Filter.Tendsto (fun p' => ‖Psi μ n r x - Psi μ n r p'‖) (nhdsWithin p (Ioi p))
        (nhds ‖Psi μ n r x - Psi μ n r p‖) :=
      ((continuous_const.sub hcont).norm.tendsto p).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with p' hp' using hstep p' hp'
  rw [key]
  have hA : ‖Psi μ n r p - 1‖ ≤ exp (p ^ 2 / 2) * e0 := by
    rw [key] at h0
    have := mul_le_mul_of_nonneg_left h0 (exp_pos (p ^ 2 / 2)).le
    rwa [← mul_assoc, hE, one_mul] at this
  have hB : ‖Psi μ n r x - 1‖ ≤ ‖Psi μ n r x - Psi μ n r p‖ + ‖Psi μ n r p - 1‖ := by
    have : Psi μ n r x - 1 = (Psi μ n r x - Psi μ n r p) + (Psi μ n r p - 1) := by ring
    rw [this]; exact norm_add_le _ _
  have h1 := mul_le_mul_of_nonneg_left (hB.trans (add_le_add hinc hA)) (exp_pos (-x ^ 2 / 2)).le
  refine h1.trans (le_of_eq ?_)
  have e1 : exp (-x ^ 2 / 2) * exp (p ^ 2 / 2) = exp (-(x ^ 2 - p ^ 2) / 2) := by
    rw [← exp_add]; congr 1; ring
  have e2 := hE x
  rw [← e1]
  linear_combination (m / r * (α * (x ^ 3 - p ^ 3) / 3 + γ * (x ^ 5 - p ^ 5) / 5)) * e2

end

/-! ### The normalized sum -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma integrable_normalized (h : IsStandardizedLaw μ) (n : ℕ+) :
    Integrable (fun x : ℝ => x) (normalizedLaw μ n) :=
  int_id (BerryEsseen.VanBeek.standardized_sum h n)

end

/-! ### Bounds at the nodes and on the cells -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- normalised derivative `f(s) + f'(s)/s` -/
private noncomputable def Qf (μ : Measure ℝ) (s : ℝ) : ℂ :=
  charFun μ s + (∫ y : ℝ, (y * Complex.I) * Complex.exp (s * y * Complex.I) ∂μ) / s

section
variable {n : ℕ} {r T α γ : ℝ} {N k : ℕ} {mm J L : ℕ → ℝ}

private noncomputable def Fc (T : ℝ) (N : ℕ) (mm : ℕ → ℝ) (i : ℕ) : ℝ :=
  mm i * (T ^ 3 * ((i + 1 : ℝ) ^ 3 - i ^ 3) / (3 * N ^ 3))
private noncomputable def Gc (T : ℝ) (N : ℕ) (mm : ℕ → ℝ) (i : ℕ) : ℝ :=
  mm i * (T ^ 5 * ((i + 1 : ℝ) ^ 5 - i ^ 5) / (5 * N ^ 5))

private lemma node_bound (h : IsStandardizedLaw μ) (hn : 1 ≤ n) (hr : 0 < r) (hrn : r ^ 2 = n)
    (hT : 0 < T)
    (hN : 0 < N) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hmm0 : ∀ i, 0 ≤ mm i)
    (hmm : ∀ i < k, ∀ t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N), ‖charFun μ (T * t / r)‖ ^ (n - 1) ≤
        mm i)
    (hw : ∀ t ∈ Ioo (0 : ℝ) ((k : ℝ) / N), ‖Qf μ (T * t / r)‖ ≤ (T * t / r) * (α + γ * (T * t) ^ 2))
    (hJ0 : 0 ≤ J 0) (hL0 : 0 ≤ L 0)
    (hJ : ∀ i < k, exp (-(T ^ 2 * (2 * i + 1) / (2 * N ^ 2))) * J i + Fc T N mm i ≤ J (i + 1))
    (hL : ∀ i < k, exp (-(T ^ 2 * (2 * i + 1) / (2 * N ^ 2))) * L i + Gc T N mm i ≤ L (i + 1)) :
    ∀ m ≤ k, ‖charFun μ (T * (m / N) / r) ^ n - Complex.ofReal (exp (-(T * (m / N)) ^ 2 / 2))‖ ≤
      1 / r * (α * J m + γ * L m) := by
  have hP := h.probability
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_div, mul_zero, charFun_zero, probReal_univ]
    simp only [Complex.ofReal_one, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, exp_zero, sub_self, norm_zero, one_div]
    positivity
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have hpx : T * (m / N) ≤ T * (((m + 1 : ℕ) : ℝ) / N) := by gcongr; omega
    have hconv : ∀ u ∈ Ioo (T * ((m : ℝ) / N)) (T * (((m + 1 : ℕ) : ℝ) / N)),
        u / T ∈ Ioo ((m : ℝ) / N) ((m + 1 : ℝ) / N) ∧ T * (u / T) = u := fun u hu => by
      refine ⟨⟨?_, ?_⟩, by field_simp⟩
      · rw [lt_div_iff₀ hT]; linarith [hu.1]
      · rw [div_lt_iff₀ hT]; have := hu.2; push_cast at this; linarith
    have h2 := diff_step h hn hr hrn (p := T * (m / N)) (x := T * (((m + 1 : ℕ) : ℝ) / N)) (m :=
        mm m)
      (α := α) (γ := γ) (by positivity) hpx (hmm0 m) hα hγ
      (fun u hu => by
        obtain ⟨a1, a2⟩ := hconv u hu
        have := hmm m (by omega) _ a1; rwa [a2] at this)
      (fun u hu => by
        obtain ⟨a1, a2⟩ := hconv u hu
        have h3 : u / T ∈ Ioo (0 : ℝ) ((k : ℝ) / N) := by
          refine ⟨lt_of_le_of_lt (by positivity) a1.1, a1.2.trans_le ?_⟩
          gcongr; exact_mod_cast hm
        have := hw _ h3; rwa [a2] at this) h1
    refine h2.trans ?_
    have hj := hJ m (by omega)
    have hl := hL m (by omega)
    have ee : exp (-((T * (((m + 1 : ℕ) : ℝ) / N)) ^ 2 - (T * (m / N)) ^ 2) / 2) =
        exp (-(T ^ 2 * (2 * m + 1) / (2 * N ^ 2))) := by
      congr 1; push_cast; field_simp; ring
    rw [ee]
    set E := exp (-(T ^ 2 * (2 * m + 1) / (2 * N ^ 2)))
    have e2 : E * (1 / r * (α * J m + γ * L m)) +
        mm m / r * (α * ((T * (((m + 1 : ℕ) : ℝ) / N)) ^ 3 -
        (T * (m / N)) ^ 3) / 3 + γ * ((T * (((m + 1 : ℕ) : ℝ) / N)) ^ 5 - (T * (m / N)) ^ 5) / 5) =
        1 / r * (α * (E * J m + Fc T N mm m) + γ * (E * L m + Gc T N mm m)) := by
      unfold Fc Gc; push_cast; field_simp; ring
    rw [e2]
    gcongr

private lemma cell_bound (h : IsStandardizedLaw μ) (hn : 1 ≤ n) (hr : 0 < r) (hrn : r ^ 2 = n)
    (hT : 0 < T)
    (hN : 0 < N) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hmm0 : ∀ i, 0 ≤ mm i)
    (hmm : ∀ i < k, ∀ t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N), ‖charFun μ (T * t / r)‖ ^ (n - 1) ≤
        mm i)
    (hw : ∀ t ∈ Ioo (0 : ℝ) ((k : ℝ) / N), ‖Qf μ (T * t / r)‖ ≤ (T * t / r) * (α + γ * (T * t) ^ 2))
    {i : ℕ} (hi : i < k) {e0 : ℝ} (he0 : 0 ≤ e0)
    (h0 : ‖charFun μ (T * (i / N) / r) ^ n - Complex.ofReal (exp (-(T * (i / N)) ^ 2 / 2))‖ ≤ e0)
    {t : ℝ} (ht : t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N)) :
    ‖charFun μ (T * t / r) ^ n - Complex.ofReal (exp (-(T * t) ^ 2 / 2))‖ ≤
      e0 + mm i / r * (α * ((T * t) ^ 3 - (T * (i / N)) ^ 3) / 3 +
        γ * ((T * t) ^ 5 - (T * (i / N)) ^ 5) / 5) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hconv : ∀ u ∈ Ioo (T * ((i : ℝ) / N)) (T * t),
      u / T ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N) ∧ T * (u / T) = u := fun u hu => by
    refine ⟨⟨?_, lt_trans ?_ ht.2⟩, by field_simp⟩
    · rw [lt_div_iff₀ hT]; linarith [hu.1]
    · rw [div_lt_iff₀ hT]; linarith [hu.2]
  have h2 := diff_step h hn hr hrn (p := T * (i / N)) (x := T * t) (m := mm i)
    (α := α) (γ := γ) (by positivity) (mul_le_mul_of_nonneg_left ht.1.le hT.le) (hmm0 i) hα hγ
    (fun u hu => by
      obtain ⟨a1, a2⟩ := hconv u hu
      have := hmm i hi _ a1; rwa [a2] at this)
    (fun u hu => by
      obtain ⟨a1, a2⟩ := hconv u hu
      have h3 : u / T ∈ Ioo (0 : ℝ) ((k : ℝ) / N) := by
        refine ⟨lt_of_le_of_lt (by positivity) a1.1, a1.2.trans_le ?_⟩
        gcongr; exact_mod_cast hi
      have := hw _ h3; rwa [a2] at this) h0
  refine h2.trans (add_le_add ?_ le_rfl)
  have hexp : exp (-((T * t) ^ 2 - (T * (i / N)) ^ 2) / 2) ≤ 1 := by
    rw [exp_le_one_iff]
    have : (T * ((i : ℝ) / N)) ^ 2 ≤ (T * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht.1.le hT.le) 2
    linarith
  exact mul_le_of_le_one_left he0 hexp
end

end

/-! ### The master estimate -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

set_option maxHeartbeats 800000 in
-- The hypotheses of the grid estimate make the elaboration of its cell bounds expensive.
/-- **Master estimate.** Grid bound for the distribution function error. -/
private lemma master (h : IsStandardizedLaw μ) (n : ℕ+) {r T Th Tl α γ : ℝ} (hrd : r = √(n.1 : ℝ))
    (hTh : 0 < Th) (hThT : Th ≤ T) (hTTl : T ≤ Tl) {N k : ℕ} (hN : 100 ≤ N) (hk1 : 1 ≤ k)
    (hk2 : 2 * k ≤ N) (hα : 0 ≤ α) (hγ : 0 ≤ γ) {K mm Q J L G2 : ℕ → ℝ}
    (hK0 : 103 / 100 * N / π ≤ K 0) (hK : ∀ i, 1 ≤ i → i < N → k1 (i / N) ≤ K i)
    (hmm0 : ∀ i, 0 ≤ mm i)
    (hmm : ∀ i < k, ∀ t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N),
      ‖charFun μ (T * t / r)‖ ^ (n.1 - 1) ≤ mm i)
    (hQ : ∀ i, k ≤ i → i < N → ∀ t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N),
      ‖charFun μ (T * t / r)‖ ^ n.1 ≤ Q i)
    (hw : ∀ t ∈ Ioo (0 : ℝ) ((k : ℝ) / N), ‖Qf μ (T * t / r)‖ ≤ (T * t / r) * (α + γ * (T * t) ^ 2))
    (hJ0 : 0 ≤ J 0) (hL0 : 0 ≤ L 0) (hJp : ∀ i, 0 ≤ J i) (hLp : ∀ i, 0 ≤ L i)
    (hJ : ∀ i < k, exp (-(T ^ 2 * (2 * i + 1) / (2 * N ^ 2))) * J i + Fc T N mm i ≤ J (i + 1))
    (hL : ∀ i < k, exp (-(T ^ 2 * (2 * i + 1) / (2 * N ^ 2))) * L i + Gc T N mm i ≤ L (i + 1))
    (hG2 : ∀ i < k, (exp (-(Tl * (i / N)) ^ 2 / 2) + exp (-(Tl * ((i + 1) / N)) ^ 2 / 2)) / 2 +
      Tl ^ 2 / (12 * N ^ 2) ≤ G2 i) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      (∑ i ∈ Finset.Ico 0 k,
          K i * (1 / r * (α * (J i + Fc T N mm i) + γ * (L i + Gc T N mm i)))) / N +
      Tl / T * ((∑ i ∈ Finset.Ico 0 k, pU (i / N) * G2 i) / N) +
      (∑ i ∈ Finset.Ico k N, K i * Q i) / N +
      1 / π * (exp (-(Th * (k / N)) ^ 2 / 2) * rT ((Th * (k / N)) ^ 2 / 2) / 2) := by
  have hP := h.probability
  have hPn := normalizedLaw_probability h n
  have hn : 1 ≤ n.1 := n.2
  have hn' : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 hn'
  have hrn : r ^ 2 = n.1 := by rw [hrd]; exact Real.sq_sqrt hn'.le
  have hT : 0 < T := hTh.trans_le hThT
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN100 : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : (0 : ℝ) < k / N := div_pos (by exact_mod_cast hk1) hN'
  have ht1 : (k : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']; have : (2 * k : ℝ) ≤ N := by exact_mod_cast hk2
    linarith
  have hFp : ∀ i, 0 ≤ Fc T N mm i := fun i => by
    unfold Fc
    have : (0 : ℝ) ≤ (i + 1 : ℝ) ^ 3 - i ^ 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg i) (by linarith : (i : ℝ) ≤ i + 1) 3; linarith
    have := hmm0 i; positivity
  have hGp : ∀ i, 0 ≤ Gc T N mm i := fun i => by
    unfold Gc
    have : (0 : ℝ) ≤ (i + 1 : ℝ) ^ 5 - i ^ 5 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg i) (by linarith : (i : ℝ) ≤ i + 1) 5; linarith
    have := hmm0 i; positivity
  have hnode := node_bound h hn hr hrn hT hN0 hα hγ hmm0 hmm hw hJ0 hL0 hJ hL
  have hcf : ∀ t, charFun (normalizedLaw μ n) (T * t) = charFun μ (T * t / r) ^ n.1 := fun t => by
    rw [hrd]
    exact BerryEsseen.VanBeek.char_sum h n _
  have hin : ∀ {i : ℕ}, i < N → ∀ {t : ℝ}, t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N) →
      t ∈ Ioo (0 : ℝ) 1 :=
    fun {i} hi {t} ht => by
      refine ⟨lt_of_le_of_lt (by positivity) ht.1, ht.2.trans_le ?_⟩
      rw [div_le_one hN']; exact_mod_cast hi
  -- bound for the first integrand on a cell
  have hc1 : ∀ i, 0 ≤ i → i < k → ∀ t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N),
      k1 t * ‖charFun (normalizedLaw μ n) (T * t) - charFun (gaussianReal 0 1) (T * t)‖ ≤
        K i * (1 / r * (α * (J i + Fc T N mm i) + γ * (L i + Gc T N mm i))) := by
    intro i _ hi t ht
    have htu := hin (by omega) ht
    rw [hcf, charFun_gauss]
    have hk1p : 0 ≤ k1 t := Real.sqrt_nonneg _
    have hTt : T * (i / N) ≤ T * t := mul_le_mul_of_nonneg_left ht.1.le hT.le
    have hTt2 : T * t ≤ T * ((i + 1) / N) := mul_le_mul_of_nonneg_left ht.2.le hT.le
    have hTt0 : 0 ≤ T * t := mul_nonneg hT.le htu.1.le
    have hBp : 0 ≤ 1 / r * (α * (J i + Fc T N mm i) + γ * (L i + Gc T N mm i)) := by
      have := hJp i; have := hLp i; have := hFp i; have := hGp i; positivity
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · -- the first cell
      have h1 := cell_bound h hn hr hrn hT hN0 hα hγ hmm0 hmm hw hi (e0 := 0) le_rfl (by simp) ht
      set u := t * N with hu
      have hu0 : 0 < u := mul_pos htu.1 hN'
      have hu1 : u ≤ 1 := by
        have := ht.2.le; rw [le_div_iff₀ hN'] at this; push_cast at this; linarith
      have htN : t ≤ 1 / 100 := by
        have : t = u / N := by rw [hu]; field_simp
        rw [this, div_le_div_iff₀ hN' (by norm_num)]; nlinarith
      have h2 := k1_small htu.1 htN
      have e1 : 0 + mm 0 / r * (α * ((T * t) ^ 3 - (T * (((0 : ℕ) : ℝ) / N)) ^ 3) / 3 +
          γ * ((T * t) ^ 5 - (T * (((0 : ℕ) : ℝ) / N)) ^ 5) / 5) =
          1 / r * (α * (Fc T N mm 0 * u ^ 3) + γ * (Gc T N mm 0 * u ^ 5)) := by
        unfold Fc Gc; rw [hu]; push_cast; field_simp; ring
      rw [e1] at h1
      have h3 : 1 / r * (α * (Fc T N mm 0 * u ^ 3) + γ * (Gc T N mm 0 * u ^ 5)) ≤
          u * (1 / r * (α * (J 0 + Fc T N mm 0) + γ * (L 0 + Gc T N mm 0))) := by
        have p3 : u ^ 3 ≤ u := by nlinarith [mul_pos hu0 hu0]
        have p5 : u ^ 5 ≤ u := by
          have : u ^ 4 ≤ 1 := pow_le_one₀ hu0.le hu1
          nlinarith
        have a1 := mul_le_mul_of_nonneg_left p3 (hFp 0)
        have a2 := mul_le_mul_of_nonneg_left p5 (hGp 0)
        have b1 : Fc T N mm 0 * u ^ 3 ≤ u * (J 0 + Fc T N mm 0) :=
            by nlinarith [mul_nonneg hu0.le (hJp 0)]
        have b2 : Gc T N mm 0 * u ^ 5 ≤ u * (L 0 + Gc T N mm 0) :=
            by nlinarith [mul_nonneg hu0.le (hLp 0)]
        have c1 := mul_le_mul_of_nonneg_left b1 hα
        have c2 := mul_le_mul_of_nonneg_left b2 hγ
        have c3 := mul_le_mul_of_nonneg_left (add_le_add c1 c2) (by positivity : 0 ≤ 1 / r)
        refine c3.trans (le_of_eq ?_); ring
      have h4 := mul_le_mul h2 (h1.trans h3) (norm_nonneg _) (by have := htu.1; positivity)
      refine h4.trans ?_
      have e2 : 103 / 100 / (π * t) *
          (u * (1 / r * (α * (J 0 + Fc T N mm 0) + γ * (L 0 + Gc T N mm 0)))) =
          103 / 100 * N / π * (1 / r * (α * (J 0 + Fc T N mm 0) + γ * (L 0 + Gc T N mm 0))) := by
        have := htu.1.ne'
        rw [hu]; field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right hK0 hBp
    · have h1 := cell_bound h hn hr hrn hT hN0 hα hγ hmm0 hmm hw hi
        (e0 := 1 / r * (α * J i + γ * L i)) (by have := hJp i; have := hLp i; positivity)
        (hnode i hi.le) ht
      have h2 : k1 t ≤ K i :=
        (k1_antitone (by positivity) ht.1.le htu.2).trans (hK i hi0 (by omega))
      refine mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) (hk1p.trans h2)
      have p3 : (T * t) ^ 3 ≤ (T * ((i + 1) / N)) ^ 3 := pow_le_pow_left₀ hTt0 hTt2 3
      have p5 : (T * t) ^ 5 ≤ (T * ((i + 1) / N)) ^ 5 := pow_le_pow_left₀ hTt0 hTt2 5
      have e1 : 1 / r * (α * (J i + Fc T N mm i) + γ * (L i + Gc T N mm i)) =
          1 / r * (α * J i + γ * L i) +
              mm i / r * (α * ((T * ((i + 1) / N)) ^ 3 - (T * (i / N)) ^ 3) / 3 +
            γ * ((T * ((i + 1) / N)) ^ 5 - (T * (i / N)) ^ 5) / 5) := by
        unfold Fc Gc; field_simp; ring
      rw [e1]
      have := hmm0 i
      gcongr
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (cdf (normalizedLaw μ n) x - normalCDF x) ≤
      (∑ i ∈ Finset.Ico 0 k,
          K i * (1 / r * (α * (J i + Fc T N mm i) + γ * (L i + Gc T N mm i)))) / N +
      Tl / T * ((∑ i ∈ Finset.Ico 0 k, pU (i / N) * G2 i) / N) +
      (∑ i ∈ Finset.Ico k N, K i * Q i) / N +
      1 / π * (exp (-(Th * (k / N)) ^ 2 / 2) * rT ((Th * (k / N)) ^ 2 / 2) / 2) := by
    intro σ hσ
    obtain ⟨f1, f2, f3, i1, i2, i3, b1, b2, b3, hb⟩ := smoothing_sided (normalizedLaw μ n)
      (integrable_normalized h n) hT x ht0 (by linarith) hTh hThT hσ
    rw [normalCDF, cdf_eq_real, cdf_eq_real]
    refine hb.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl)
    · have := integral_cells hN0 i1 (k0 := 0) (k1 := k) (Nat.zero_le _) (by omega)
        (fun i hi1 hi2 t ht => (le_abs_self _).trans ((b1 t (hin (by omega) ht)).trans
          (hc1 i hi1 hi2 t ht)))
      simpa using this
    · refine le_trans ?_ (gauss_part hT hTTl hN0 hk2 hG2)
      refine intervalIntegral.integral_mono_on_of_le_Ioo ht0.le (i2.mono_set ?_)
        ((continuous_pU.mul (by fun_prop)).intervalIntegrable _ _) fun t ht => ?_
      · rw [uIcc_of_le ht0.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl (by linarith)
      · refine (le_abs_self _).trans ((b2 t ⟨ht.1, by linarith [ht.2]⟩).trans ?_)
        exact mul_le_mul_of_nonneg_right (k2_le_pU ht.1 (by linarith [ht.2])) (exp_pos _).le
    · have := integral_cells hN0 i3 (k0 := k) (k1 := N) (by omega) le_rfl
        (c := fun i => K i * Q i)
        (fun i hi1 hi2 t ht => (le_abs_self _).trans ((b3 t (hin hi2 ht)).trans (by
          have htu := hin hi2 ht
          have hk1p : 0 ≤ k1 t := Real.sqrt_nonneg _
          have h2 : k1 t ≤ K i := (k1_antitone (div_pos (by exact_mod_cast (by omega : 0 < i)) hN')
            ht.1.le htu.2).trans (hK i (by omega) hi2)
          rw [hcf, norm_pow]
          exact mul_le_mul h2 (hQ i hi1 hi2 t ht) (by positivity) (hk1p.trans h2))))
      rwa [div_self hN'.ne'] at this
  rw [abs_le]
  constructor
  · have := key (-1) (Or.inr rfl); linarith
  · have := key 1 (Or.inl rfl); linarith

end

/-! ### Fixed-point tables of cosine and sine -/

section
open Real Set

/-- fixed-point scale -/
@[irreducible] private def S0 : ℕ := 1000000000000

/-- evaluate a natural number before continuing -/
private def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] private lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n :=
    by cases n <;> rfl

/-- coefficients of a majorant `cos y ≤ 1 + c - a y² + b y³`, in units of `10^{-12}` -/
private structure CosMajorant where
  /-- constant term -/
  c : ℕ
  /-- quadratic coefficient -/
  a : ℕ
  /-- cubic coefficient -/
  b : ℕ

/-- the 30 verified cosine majorants (28 selected by the grids) -/
private def duals : List CosMajorant := [
  ⟨0, 500000000000, 99171900000⟩, ⟨0, 480619052645, 94377389307⟩,
  ⟨0, 460951758965, 89638536427⟩, ⟨0, 440329322026, 84786394558⟩,
  ⟨0, 418843771438, 79847328900⟩, ⟨0, 396594070507, 74847485633⟩,
  ⟨0, 373685362831, 69812645584⟩, ⟨0, 350228167539, 64768082577⟩,
  ⟨0, 326337530038, 59738427332⟩, ⟨0, 302132135509, 54747537701⟩,
  ⟨0, 277733392677, 49818376019⟩, ⟨0, 253264495645, 44972894244⟩,
  ⟨0, 228849471739, 40231927537⟩, ⟨0, 204612223397, 35615096834⟩,
  ⟨0, 180675572187, 31140720932⟩, ⟨0, 157160312983, 26825738494⟩,
  ⟨0, 134184286242, 22685640346⟩, ⟨0, 111861476093, 18734412332⟩,
  ⟨0, 90301141788, 14984488943⟩, ⟨0, 69606989665, 11446717829⟩,
  ⟨0, 49876392478, 8130335258⟩, ⟨0, 31199662476, 5042952490⟩,
  ⟨0, 13659384141, 2190552949⟩, ⟨47964288557, 641866462658, 138582654793⟩,
  ⟨34664388425, 627805625655, 134285694291⟩, ⟨28078544430, 619394488092, 131760845082⟩,
  ⟨21837454539, 610042377926, 128992362049⟩, ⟨13574713209, 594214371172, 124397067157⟩,
  ⟨7132621312, 576175446752, 119292825985⟩, ⟨1902591823, 548578640757, 111743805271⟩]

private def cd : ℕ := 999969482577
private def sd : ℕ := 7812420527
private def stC (C S : ℕ) : ℕ := (S0 + sd + C * cd / S0) - (cd + S * sd / S0)
private def stS (C S : ℕ) : ℕ := (S0 + C * sd / S0 + S * cd / S0) - (sd + cd)

/-- majorant check on the cell `[i/128, (i+1)/128]` -/
private def dualCell (i C S E : ℕ) (d : CosMajorant) : Bool :=
  (Nat.ble (d.a * (i * i) * 128 + (C + E) * 2097152) ((2 * S0 + d.c) * 2097152 +
      d.b * (i * i * i)) &&
    Nat.ble (d.a * (i * i) * 128 + (C + E) * 2097152 + 256 * d.a * i + (S0 + E) * 16384 +
        S0 * 64 +
      (d.a * 128 - 3 * d.b * i)) ((2 * S0 + d.c) * 2097152 + d.b * (i * i * i) +
      3 * d.b * (i * i) + S * 16384)) ||
  (Nat.ble (393216 * d.a + S0 * (i * i)) (196608 * S0 + 3072 * d.b * i) &&
    Nat.ble (393216 * d.a + S0 * ((i + 1) * (i + 1))) (196608 * S0 + 3072 * d.b * (i + 1)))

/-- anchor for the cubic certificate, in thousandths -/
private def rAnchor (i : ℕ) : ℕ :=
  bif Nat.ble 256 i then min (1400 + 200 * (i - 256) / 128) 1525 else 1150 + 250 * (i - 128) / 128

/-- certificate for the real-part inequality on the cell `[i/128, (i+1)/128]` -/
private def cubicCell (i C S E : ℕ) : Bool :=
  force ((7 * S0 / 10 + (S - (S0 + E + S0 / 128 + 1)) * 16384 / ((i + 1) * (i + 1))) -
    (S0 * 128 / i + 1 + ((S0 + E + S0 / 128 + 1 - S) * 16384 / (i * i) + 1))) fun a =>
  force ((2 * S0 - (C + E + S0 / 128 + 1)) * 128 / (i + 1)) fun c =>
  force (rAnchor i) fun r =>
  force (2 * r * (S0 / 1000) - (21 * S0 * S0 / (20 * a) + 1)) fun q =>
  (Nat.ble 1 a && Nat.ble (21 * S0 * S0) (20 * a * (2 * r * (S0 / 1000) - q)) &&
    Nat.ble (a * (r * r) * S0) (c * 1000000 * S0 + a * (2 * r * q) * 1000) &&
    Nat.ble (20 * a * (q * (r * r))) (7 * S0 * S0 * 1000000)) ||
  (Nat.ble 480 i && Nat.ble (39 * S0) (100 * a) && Nat.ble (7 * S0) (20 * c))

/-- run through the table of cosines and sines -/
private def trigLoop (chk : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n + 1, i, C, S, E => (chk i C S E) && (force (stC C S) fun C' => force (stS C S) fun S' =>
      force (E + E / 127 + 10) fun E' => force (i + 1) fun i' => trigLoop chk n i' C' S' E')

private def dualChk (i C S E : ℕ) : Bool := duals.all (dualCell i C S E)
private def cubicChk (i C S E : ℕ) : Bool := Nat.ble i 127 || cubicCell i C S E

end

/-! ### Soundness of the tables -/

section
open Real Set

private lemma cos_taylor2 (y : ℝ) {d : ℝ} (hd : 0 ≤ d) : cos
    (y + d) ≤ cos y - sin y * d + d ^ 2 / 2 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun d : ℝ => y + d) 1 x := fun x => (hasDerivAt_id x).const_add y
  have h := nonneg_of_hasDerivAt (f := fun d => cos y - sin y * d + d ^ 2 / 2 - cos (y + d))
    (f' := fun d => -sin y + d + sin (y + d)) (by simp)
    (fun x => by
      refine ((((hasDerivAt_const x (cos y)).sub ((hasDerivAt_id x).const_mul (sin y))).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((h1 x).cos)).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by
      have h2 := abs_sin_sub_sin_le (y + x) y
      rw [add_sub_cancel_left, abs_of_nonneg hx] at h2
      linarith [(abs_le.1 h2).1]) hd
  linarith

/-- table invariant -/
private def TInv (i C S E : ℕ) : Prop :=
  |(C : ℝ) / S0 - (1 + cos (i / 128))| ≤ E / S0 ∧ |(S : ℝ) / S0 - (1 + sin (i / 128))| ≤ E / S0

private lemma S0_real : ((S0 : ℕ) : ℝ) = 10 ^ 12 := by norm_num [S0]

private lemma tinv_zero : TInv 0 (2 * S0) S0 0 := by
  have h : (S0 : ℝ) ≠ 0 := by rw [S0_real]; norm_num
  constructor
  · rw [Nat.cast_mul, mul_div_assoc, div_self h]; norm_num
  · rw [div_self h]; norm_num

private lemma cd_close : |(cd : ℝ) / 10 ^ 12 - cos (1 / 128)| ≤ 1 / 10 ^ 12 := by
  have h1 := cos_le_quartic (1 / 128)
  have h2 := cos_ge_sextic (y := 1 / 128) (by norm_num)
  rw [abs_le]; unfold cd; constructor <;> norm_num at * <;> linarith

private lemma sd_close : |(sd : ℝ) / 10 ^ 12 - sin (1 / 128)| ≤ 1 / 10 ^ 12 := by
  have h1 := sin_le_quintic (y := 1 / 128) (by norm_num)
  have h2 := sin_ge_cubic (y := 1 / 128) (by norm_num)
  rw [abs_le]; unfold sd; constructor <;> norm_num at * <;> linarith

private lemma cast_sub_close {a b : ℕ} {t e : ℝ} (ht : 0 ≤ t) (h : |(a : ℝ) - b - t| ≤ e) :
    |((a - b : ℕ) : ℝ) - t| ≤ e := by
  rcases le_total b a with hab | hab
  · rwa [Nat.cast_sub hab]
  · rw [Nat.sub_eq_zero_of_le hab]
    have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [abs_le] at *
    push_cast
    constructor <;> linarith [h.1, h.2]

private lemma div_close (a : ℕ) {b : ℕ} (hb : 0 < b) : |((a / b : ℕ) : ℝ) - a / b| ≤ 1 := by
  have h1 : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le
  have h2 : (a : ℝ) / b < (a / b : ℕ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hb)]
    have h3 : a < (a / b + 1) * b := by
      have := Nat.lt_mul_div_succ a hb
      rwa [mul_comm] at this
    exact_mod_cast h3
  rw [abs_le]; constructor <;> linarith

/-- one rotation, real-variable error estimate -/
private lemma rot_err {c s x y u v e : ℝ} (hx : |x - c| ≤ e) (hy : |y - s| ≤ e) (he : 0 ≤ e)
    (hu : |u - cos (1 / 128)| ≤ 1 / 10 ^ 12) (hv : |v - sin (1 / 128)| ≤ 1 / 10 ^ 12)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    |(x * u - y * v) - (c * cos (1 / 128) - s * sin (1 / 128))| ≤ e * (1 + 1 / 127) + 2 / 10 ^ 12 ∧
    |(x * v + y * u) - (c * sin (1 / 128) + s * cos (1 / 128))| ≤ e * (1 + 1 / 127) + 2 / 10 ^ 12 :=
        by
  have hu1 : |u| ≤ 1 + 1 / 10 ^ 12 := by
    have := abs_cos_le_one (1 / 128)
    calc |u| = |(u - cos (1 / 128)) + cos (1 / 128)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hv1 : |v| ≤ 1 / 128 + 1 / 10 ^ 12 := by
    have h1 : |sin (1 / 128)| ≤ 1 / 128 := by
      have := abs_sin_le_abs (x :=
          1 / 128); rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)] at this
    calc |v| = |(v - sin (1 / 128)) + sin (1 / 128)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have p : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun {a b A B} h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have a1 := p hx hu1
  have a2 := p hy hv1
  have a3 := p hc hu
  have a4 := p hs hv
  have b1 := p hx hv1
  have b2 := p hy hu1
  have b3 := p hc hv
  have b4 := p hs hu
  have hE : e * (1 + 1 / 10 ^ 12) + e * (1 / 128 + 1 / 10 ^ 12) ≤ e * (1 + 1 / 127) := by nlinarith
  constructor
  · have e1 : (x * u - y * v) - (c * cos (1 / 128) - s * sin (1 / 128)) =
        (x - c) * u - (y - s) * v + (c * (u - cos (1 / 128)) - s * (v - sin (1 / 128))) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) (abs_sub _ _)) ?_)
    linarith
  · have e1 : (x * v + y * u) - (c * sin (1 / 128) + s * cos (1 / 128)) =
        ((x - c) * v + (y - s) * u) + (c * (v - sin (1 / 128)) + s * (u - cos (1 / 128))) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) ?_)
    linarith

private lemma tinv_step {i C S E : ℕ} (h : TInv i C S E) :
    TInv (i + 1) (stC C S) (stS C S) (E + E / 127 + 10) := by
  obtain ⟨h1, h2⟩ := h
  rw [S0_real] at h1 h2
  have hc := abs_cos_le_one ((i : ℝ) / 128)
  have hs := abs_sin_le_one ((i : ℝ) / 128)
  have hx : |((C : ℝ) / 10 ^ 12 - 1) - cos (i / 128)| ≤ (E : ℝ) / 10 ^ 12 := by
    rw [show ((C : ℝ) / 10 ^ 12 - 1) - cos (i / 128) = C / 10 ^ 12 - (1 + cos (i / 128)) by ring]
    exact h1
  have hy : |((S : ℝ) / 10 ^ 12 - 1) - sin (i / 128)| ≤ (E : ℝ) / 10 ^ 12 := by
    rw [show ((S : ℝ) / 10 ^ 12 - 1) - sin (i / 128) = S / 10 ^ 12 - (1 + sin (i / 128)) by ring]
    exact h2
  obtain ⟨r1, r2⟩ := rot_err hx hy (by positivity) cd_close sd_close hc hs
  have hi : ((i + 1 : ℕ) : ℝ) / 128 = i / 128 + 1 / 128 := by push_cast; ring
  have hE : (E : ℝ) / 127 - 1 ≤ ((E / 127 : ℕ) : ℝ) := by
    have := div_close E (b := 127) (by norm_num)
    rw [abs_le] at this; push_cast at this; linarith [this.1]
  have hEr : (E : ℝ) / 10 ^ 12 * (1 + 1 / 127) + 2 / 10 ^ 12 + 4 / 10 ^ 12 ≤
      ((E + E / 127 + 10 : ℕ) : ℝ) / 10 ^ 12 := by
    push_cast; rw [← sub_nonneg]
    have : 0 ≤ (((E / 127 : ℕ) : ℝ) - E / 127 + 4) / 10 ^ 12 := by
      apply div_nonneg <;> [linarith; norm_num]
    linarith
  have hS0 : 0 < S0 := by norm_num [S0]
  have q := fun a : ℕ => div_close a hS0
  have q1 := q (C * cd)
  have q2 := q (S * sd)
  have q3 := q (C * sd)
  have q4 := q (S * cd)
  have e1 : (((S0 + sd + C * cd / S0 : ℕ) : ℝ) - ((cd + S * sd / S0 : ℕ) : ℝ)) / 10 ^ 12 -
      (1 + (((C : ℝ) / 10 ^ 12 - 1) * (cd / 10 ^ 12) - ((S : ℝ) / 10 ^ 12 - 1) * (sd / 10 ^ 12))) =
      ((((C * cd / S0 : ℕ) : ℝ) - ((C * cd : ℕ) : ℝ) / S0) -
        (((S * sd / S0 : ℕ) : ℝ) - ((S * sd : ℕ) : ℝ) / S0)) / 10 ^ 12 := by
    push_cast; rw [S0_real]; ring
  have e2 : (((S0 + C * sd / S0 + S * cd / S0 : ℕ) : ℝ) - ((sd + cd : ℕ) : ℝ)) / 10 ^ 12 -
      (1 + (((C : ℝ) / 10 ^ 12 - 1) * (sd / 10 ^ 12) + ((S : ℝ) / 10 ^ 12 - 1) * (cd / 10 ^ 12))) =
      ((((C * sd / S0 : ℕ) : ℝ) - ((C * sd : ℕ) : ℝ) / S0) +
        (((S * cd / S0 : ℕ) : ℝ) - ((S * cd : ℕ) : ℝ) / S0)) / 10 ^ 12 := by
    push_cast; rw [S0_real]; ring
  have g1 : |(((S0 + sd + C * cd / S0 : ℕ) : ℝ) - ((cd + S * sd / S0 : ℕ) : ℝ)) / 10 ^ 12 -
      (1 + cos (i / 128 + 1 / 128))| ≤ ((E + E / 127 + 10 : ℕ) : ℝ) / 10 ^ 12 := by
    refine le_trans ?_ hEr
    rw [cos_add]
    have b : |((((C * cd / S0 : ℕ) : ℝ) - ((C * cd : ℕ) : ℝ) / S0) -
        (((S * sd / S0 : ℕ) : ℝ) - ((S * sd : ℕ) : ℝ) / S0)) / 10 ^ 12| ≤ 4 / 10 ^ 12 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by norm_num)
      linarith
    rw [← e1] at b
    calc _ ≤ _ := abs_sub_le _ (1 + (((C : ℝ) / 10 ^ 12 - 1) * (cd / 10 ^ 12) -
          ((S : ℝ) / 10 ^ 12 - 1) * (sd / 10 ^ 12))) _
      _ ≤ _ := by
        have : ∀ p q : ℝ, (1 + p) - (1 + q) = p - q := fun p q => by ring
        rw [this]; linarith
  have g2 : |(((S0 + C * sd / S0 + S * cd / S0 : ℕ) : ℝ) - ((sd + cd : ℕ) : ℝ)) / 10 ^ 12 -
      (1 + sin (i / 128 + 1 / 128))| ≤ ((E + E / 127 + 10 : ℕ) : ℝ) / 10 ^ 12 := by
    refine le_trans ?_ hEr
    rw [sin_add, add_comm (sin _ * cos _)]
    have b : |((((C * sd / S0 : ℕ) : ℝ) - ((C * sd : ℕ) : ℝ) / S0) +
        (((S * cd / S0 : ℕ) : ℝ) - ((S * cd : ℕ) : ℝ) / S0)) / 10 ^ 12| ≤ 4 / 10 ^ 12 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
      linarith
    rw [← e2] at b
    calc _ ≤ _ := abs_sub_le _ (1 + (((C : ℝ) / 10 ^ 12 - 1) * (sd / 10 ^ 12) +
          ((S : ℝ) / 10 ^ 12 - 1) * (cd / 10 ^ 12))) _
      _ ≤ _ := by
        have : ∀ p q : ℝ, (1 + p) - (1 + q) = p - q := fun p q => by ring
        rw [this]; linarith
  have fin : ∀ {a b : ℕ} {t e : ℝ}, 0 ≤ t → |((a : ℝ) - b) / 10 ^ 12 - t| ≤ e / 10 ^ 12 →
      |((a - b : ℕ) : ℝ) / 10 ^ 12 - t| ≤ e / 10 ^ 12 := fun {a b t e} ht h => by
    have k : ∀ z : ℝ, |z / 10 ^ 12 - t| = |z - 10 ^ 12 * t| / 10 ^ 12 := fun z => by
      rw [show z / 10 ^ 12 - t = (z - 10 ^ 12 * t) / 10 ^ 12 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
    rw [k, div_le_div_iff_of_pos_right (by norm_num)] at h ⊢
    exact cast_sub_close (by positivity) h
  refine ⟨?_, ?_⟩
  · rw [S0_real, hi]; exact fin (by linarith [neg_one_le_cos ((i : ℝ) / 128 + 1 / 128)]) g1
  · rw [S0_real, hi]; exact fin (by linarith [neg_one_le_sin ((i : ℝ) / 128 + 1 / 128)]) g2

private lemma trigLoop_sound {chk : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ {n i C S E : ℕ}, TInv i C S E →
    trigLoop chk n i C S E = true → ∀ j, i ≤ j → j < i + n →
      ∃ C S E, TInv j C S E ∧ chk j C S E = true
  | 0, i, _, _, _, _, _, j, h1, h2 => by omega
  | n + 1, i, C, S, E, hT, h, j, h1, h2 => by
    simp only [trigLoop, force_eq, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | h3
    · exact ⟨C, S, E, hT, h.1⟩
    · exact trigLoop_sound (tinv_step hT) h.2 j h3 (by omega)

end

/-! ### Cosine majorants -/

section
open Real Set

private lemma sub_cast_ge (m n : ℕ) : (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  have : m ≤ (m - n) + n := by omega
  have : (m : ℝ) ≤ ((m - n : ℕ) : ℝ) + n := by exact_mod_cast this
  linarith

set_option maxHeartbeats 800000 in
-- The certificate inequalities are linear but involve large scaled coefficients.
private lemma dualCell_sound {i C S E c a b : ℕ} (hT : TInv i C S E)
    (h : dualCell i C S E ⟨c, a, b⟩ = true) {y : ℝ} (h1 : (i : ℝ) / 128 ≤ y)
    (h2 : y ≤ (i + 1 : ℝ) / 128) :
    cos y ≤ 1 + (c : ℝ) / 10 ^ 12 - (a : ℝ) / 10 ^ 12 * y ^ 2 + (b : ℝ) / 10 ^ 12 * y ^ 3 := by
  obtain ⟨t1, t2⟩ := hT
  rw [S0_real, abs_le] at t1 t2
  have hS : (S0 : ℝ) = 10 ^ 12 := S0_real
  simp only [dualCell, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  set p : ℝ := (i : ℝ) / 128 with hp
  have hi : (i : ℝ) = 128 * p := by rw [hp]; ring
  have hp0 : 0 ≤ p := by positivity
  set a' : ℝ := (a : ℝ) / 10 ^ 12 with ha'
  set b' : ℝ := (b : ℝ) / 10 ^ 12 with hb'
  set c' : ℝ := (c : ℝ) / 10 ^ 12 with hc'
  have ea : (a : ℝ) = 10 ^ 12 * a' := by rw [ha']; field_simp
  have eb : (b : ℝ) = 10 ^ 12 * b' := by rw [hb']; field_simp
  have ec : (c : ℝ) = 10 ^ 12 * c' := by rw [hc']; field_simp
  have hb0 : 0 ≤ b' := by positivity
  have hc0 : 0 ≤ c' := by positivity
  obtain ⟨d, rfl⟩ : ∃ d, y = p + d := ⟨y - p, by ring⟩
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d ≤ 1 / 128 := by
    have : (i + 1 : ℝ) / 128 = p + 1 / 128 := by rw [hp]; ring
    linarith
  rcases h with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · have k0 : (0 : ℝ) ≤ ((a * 128 - 3 * b * i : ℕ) : ℝ) := Nat.cast_nonneg _
    have k1 := sub_cast_ge (a * 128) (3 * b * i)
    generalize a * 128 - 3 * b * i = k at *
    have g1' : ((a * (i * i) * 128 + (C + E) * 2097152 : ℕ) : ℝ) ≤
        (((2 * S0 + c) * 2097152 + b * (i * i * i) : ℕ) : ℝ) := by exact_mod_cast g1
    have g2' : ((a * (i * i) * 128 + (C + E) * 2097152 + 256 * a * i + (S0 + E) * 16384 + S0 * 64 +
        k : ℕ) : ℝ) ≤
            (((2 * S0 + c) * 2097152 + b * (i * i * i) + 3 * b * (i * i) + S * 16384 : ℕ) : ℝ) := by
      exact_mod_cast g2
    push_cast at g1' g2' k1
    rw [hS, hi, ea, eb, ec] at g1' g2'
    rw [hi, ea, eb] at k1
    set k' : ℝ := (k : ℝ) / (10 ^ 12 * 128) with hk'
    have ek : (k : ℝ) = 10 ^ 12 * 128 * k' := by rw [hk']; field_simp
    rw [ek] at k0 k1 g2'
    have k0' : 0 ≤ k' := by linarith
    have k1' : a' - 3 * b' * p ≤ k' := by linarith
    have eC : (C : ℝ) = 10 ^ 12 * ((C : ℝ) / 10 ^ 12) := by field_simp
    have eS : (S : ℝ) = 10 ^ 12 * ((S : ℝ) / 10 ^ 12) := by field_simp
    have eE : (E : ℝ) = 10 ^ 12 * ((E : ℝ) / 10 ^ 12) := by field_simp
    rw [eC, eE] at g1' g2'
    rw [eS] at g2'
    have A0 : 0 ≤ 1 + c' - a' * p ^ 2 + b' * p ^ 3 - cos p := by linarith [t1.1]
    have A1 : 0 ≤ (1 + c' - a' * p ^ 2 + b' * p ^ 3 - cos p) +
        (-2 * a' * p + 3 * b' * p ^ 2 + sin p) * (1 / 128) - (1 / 2 + k') * (1 / 128) ^ 2 := by
      linarith [t1.1, t2.2]
    have hcos := cos_taylor2 p hd0
    set A := 1 + c' - a' * p ^ 2 + b' * p ^ 3 - cos p with hA
    set B := -2 * a' * p + 3 * b' * p ^ 2 + sin p with hB
    have m1 := mul_nonneg (sub_nonneg.2 hd1) A0
    have m2 := mul_nonneg hd0 A1
    have m3 : 0 ≤ (1 / 2 + k') * (d * (1 / 128 - d)) :=
      mul_nonneg (by linarith) (mul_nonneg hd0 (sub_nonneg.2 hd1))
    have m4 : 0 ≤ A + B * d - (1 / 2 + k') * d ^ 2 := by nlinarith
    have m5 : 0 ≤ (k' - (a' - 3 * b' * p)) * d ^ 2 := mul_nonneg (sub_nonneg.2 k1') (sq_nonneg d)
    have m6 : 0 ≤ b' * d ^ 3 := by positivity
    have e : 1 + c' - a' * (p + d) ^ 2 + b' * (p + d) ^ 3 =
        (A + B * d - (1 / 2 + k') * d ^ 2) + (k' - (a' - 3 * b' * p)) * d ^ 2 + b' * d ^ 3 +
          (cos p - sin p * d + d ^ 2 / 2) := by rw [hA, hB]; ring
    rw [e]; linarith
  · have g1' : ((393216 * a + S0 * (i * i) : ℕ) : ℝ) ≤ ((196608 * S0 + 3072 * b * i : ℕ) : ℝ) := by
      exact_mod_cast g1
    have g2' : ((393216 * a + S0 * ((i + 1) * (i + 1)) : ℕ) : ℝ) ≤
        ((196608 * S0 + 3072 * b * (i + 1) : ℕ) : ℝ) := by exact_mod_cast g2
    push_cast at g1' g2'
    rw [hS, hi, ea, eb] at g1' g2'
    have A0 : 0 ≤ (1 / 2 - a') + b' * p - p ^ 2 / 24 := by nlinarith
    have A1 : 0 ≤ (1 / 2 - a') + b' * (p + 1 / 128) - (p + 1 / 128) ^ 2 / 24 := by nlinarith
    have m1 := mul_nonneg (sub_nonneg.2 hd1) A0
    have m2 := mul_nonneg hd0 A1
    have m3 : 0 ≤ d * (1 / 128 - d) := mul_nonneg hd0 (sub_nonneg.2 hd1)
    have m4 : 0 ≤ (1 / 2 - a') + b' * (p + d) - (p + d) ^ 2 / 24 := by nlinarith
    have m5 := mul_nonneg m4 (sq_nonneg (p + d))
    have := cos_le_quartic (p + d)
    nlinarith

private lemma exists_cell {y : ℝ} (hy : 0 ≤ y) : ∃ i : ℕ, (i : ℝ) / 128 ≤ y ∧ y ≤
    (i + 1 : ℝ) / 128 := by
  refine ⟨⌊y * 128⌋₊, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; exact Nat.floor_le (by positivity)
  · rw [le_div_iff₀ (by norm_num)]; exact (Nat.lt_floor_add_one _).le

private lemma duals_far : duals.all (fun d => Nat.ble d.a (7 * d.b)) = true := by decide +kernel

/-- Every listed cubic majorizes the cosine on `[0, ∞)`. -/
private lemma dual_valid (hk : trigLoop dualChk 896 0 (2 * S0) S0 0 = true) {c a b : ℕ}
    (hm : ⟨c, a, b⟩ ∈ duals) {y : ℝ} (hy : 0 ≤ y) :
    cos y ≤ 1 + (c : ℝ) / 10 ^ 12 - (a : ℝ) / 10 ^ 12 * y ^ 2 + (b : ℝ) / 10 ^ 12 * y ^ 3 := by
  rcases le_or_gt 7 y with h7 | h7
  · have h := (List.all_eq_true.1 duals_far) _ hm
    simp only [Nat.ble_eq] at h
    have h' : (a : ℝ) ≤ 7 * b := by exact_mod_cast h
    clear hk hm h
    have h1 : (a : ℝ) / 10 ^ 12 ≤ b / 10 ^ 12 * y := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (h'.trans ?_) (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) b]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
    have h3 : (0 : ℝ) ≤ c / 10 ^ 12 := by positivity
    nlinarith [cos_le_one y]
  · obtain ⟨i, h1, h2⟩ := exists_cell hy
    have hi : i < 896 := by
      have : (i : ℝ) < 896 := by
        rw [div_le_iff₀ (by norm_num)] at h1; linarith
      exact_mod_cast this
    obtain ⟨C, S, E, hT, hc⟩ := trigLoop_sound tinv_zero hk i (Nat.zero_le _) (by omega)
    exact dualCell_sound hT ((List.all_eq_true.1 hc) _ hm) h1 h2

end

/-! ### The real-part inequality -/

section
open Real Set

private lemma nat_div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le
private lemma le_nat_div_add (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤
    ((a / b : ℕ) : ℝ) + 1 := by
  have := div_close a hb
  rw [abs_le] at this; linarith [this.1]

private lemma sub_cast_le {m n : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : (m : ℝ) - n ≤ t) :
    ((m - n : ℕ) : ℝ) ≤ t := by
  rcases le_total n m with hm | hm
  · rwa [Nat.cast_sub hm]
  · rw [Nat.sub_eq_zero_of_le hm]; simpa using ht

private lemma coefA {m1 m2 i : ℕ} (hi0' : 0 < i) {y : ℝ} (hy : 1 ≤ y) (h1 : (i : ℝ) / 128 ≤ y)
    (h2 : y ≤ (i + 1 : ℝ) / 128) (hsm : ((m1 : ℝ) - m2) / 10 ^ 12 ≤ sin y) :
    ((((7 * S0 / 10 + m1 * 16384 / ((i + 1) * (i + 1))) -
      (S0 * 128 / i + 1 + (m2 * 16384 / (i * i) + 1)) : ℕ)) : ℝ) / 10 ^ 12 * y ≤
      7 / 10 * y - 1 + sin y / y := by
  have hS : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hy0 : 0 < y := by linarith
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi0'
  have hy2 : (i : ℝ) * i / 16384 ≤ y ^ 2 := by
    have := mul_self_le_mul_self (by positivity) h1; nlinarith
  have hy3 : y ^ 2 ≤ ((i : ℝ) + 1) * (i + 1) / 16384 := by
    have := mul_self_le_mul_self hy0.le h2; nlinarith
  have hm1' : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
  have hm2' : (0 : ℝ) ≤ m2 := Nat.cast_nonneg _
  have b1 : ((7 * S0 / 10 : ℕ) : ℝ) ≤ 7 / 10 * 10 ^ 12 := by
    refine (nat_div_le _ _).trans (le_of_eq ?_); push_cast; rw [hS]; ring
  have b2 : ((m1 * 16384 / ((i + 1) * (i + 1)) : ℕ) : ℝ) ≤ m1 / y ^ 2 := by
    refine (nat_div_le _ _).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hy3 hm1'
    nlinarith
  have b3 : (10 : ℝ) ^ 12 / y ≤ ((S0 * 128 / i : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (le_nat_div_add _ hi0')
    push_cast; rw [hS, div_le_div_iff₀ hy0 hi0]
    rw [div_le_iff₀ (by norm_num)] at h1; nlinarith
  have b4 : (m2 : ℝ) / y ^ 2 ≤ ((m2 * 16384 / (i * i) : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (le_nat_div_add _ (by positivity))
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hy2 hm2'
    nlinarith
  have hR0 : 0 ≤ 7 / 10 * y - 1 + sin y / y := by
    have : -(1 : ℝ) / 6 * y ≤ 0 := by linarith
    rcases le_or_gt y (2 : ℝ) with hy2' | hy2'
    · have := sin_ge_cubic hy0.le
      have h8 : 1 - y ^ 2 / 6 ≤ sin y / y := by rw [le_div_iff₀ hy0]; linarith
      nlinarith
    · have h8 : -(1 / 2) * 1 ≤ sin y / y := by
        rw [le_div_iff₀ hy0]; nlinarith [neg_one_le_sin y]
      rcases le_or_gt y (22 / 10 : ℝ) with h9 | h9
      · have h10 : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy0.le (by linarith [pi_gt_three])
        have := div_nonneg h10 hy0.le; linarith
      · linarith
  have key : ((((7 * S0 / 10 + m1 * 16384 / ((i + 1) * (i + 1))) -
      (S0 * 128 / i + 1 + (m2 * 16384 / (i * i) + 1)) : ℕ)) : ℝ) ≤
          (7 / 10 * y - 1 + sin y / y) / y * 10 ^ 12 := by
    refine sub_cast_le (by positivity) ?_
    have e : (7 / 10 * y - 1 + sin y / y) / y * 10 ^ 12 =
        7 / 10 * 10 ^ 12 - 10 ^ 12 / y + sin y * 10 ^ 12 / y ^ 2 := by field_simp
    have b5 : (m1 : ℝ) / y ^ 2 - m2 / y ^ 2 ≤ sin y * 10 ^ 12 / y ^ 2 := by
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg y)
      rwa [div_le_iff₀ (by norm_num)] at hsm
    rw [e]; push_cast at b1 b2 b3 b4 ⊢; linarith
  have := mul_le_mul_of_nonneg_right key hy0.le
  have e : (7 / 10 * y - 1 + sin y / y) / y * 10 ^ 12 * y =
      (7 / 10 * y - 1 + sin y / y) * 10 ^ 12 := by field_simp
  rw [e] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; exact this

private lemma coefC {M i : ℕ} {y w : ℝ} (hy0 : 0 < y) (h2 : y ≤ (i + 1 : ℝ) / 128)
    (b2 : (M : ℝ) ≤ w * 10 ^ 12) : ((M * 128 / (i + 1) : ℕ) : ℝ) / 10 ^ 12 * y ≤ w := by
  have b1 : ((M * 128 / (i + 1) : ℕ) : ℝ) ≤ (M : ℝ) * (128 / (i + 1)) := by
    refine (nat_div_le _ _).trans (le_of_eq ?_); push_cast; ring
  have h3 : 128 / (i + 1 : ℝ) * y ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    rw [le_div_iff₀ (by norm_num)] at h2; linarith
  have h4 := mul_le_mul_of_nonneg_right b1 hy0.le
  have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) M)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  nlinarith

private lemma cubicCell_sound {i C S E : ℕ} (hi : 128 ≤ i) (hT : TInv i C S E)
    (h : cubicCell i C S E = true) {y x : ℝ} (h1 : (i : ℝ) / 128 ≤ y)
    (h2 : y ≤ (i + 1 : ℝ) / 128) (hx : 0 < x) (hxy : 2 / 3 * y ≤ x) :
    0 ≤ (7 / 10 * y - 1 + sin y / y) * x ^ 3 - 21 / 20 * y * x ^ 2 + (1 - cos y) * x + 7 / 20 * y :=
        by
  obtain ⟨t1, t2⟩ := hT
  rw [S0_real, abs_le] at t1 t2
  have hS : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hiR : (128 : ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : (0 : ℝ) < i := by linarith
  have hi0' : 0 < i := by omega
  have hy : 1 ≤ y := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) h1
  have hy0 : 0 < y := by linarith
  simp only [cubicCell, force_eq] at h
  set m1 := S - (S0 + E + S0 / 128 + 1) with hm1
  set m2 := S0 + E + S0 / 128 + 1 - S with hm2
  set a := (7 * S0 / 10 + m1 * 16384 / ((i + 1) * (i + 1))) - (S0 * 128 / i + 1 +
      (m2 * 16384 / (i * i) + 1)) with ha
  set c := (2 * S0 - (C + E + S0 / 128 + 1)) * 128 / (i + 1) with hc
  -- Lipschitz bounds on the cell
  have hl : |y - i / 128| ≤ 1 / 128 := by
    rw [abs_le]; constructor
    · linarith
    · have : (i + 1 : ℝ) / 128 = i / 128 + 1 / 128 := by ring
      linarith
  have hsin : sin (i / 128) - 1 / 128 ≤ sin y := by
    have := (abs_le.1 ((abs_sin_sub_sin_le y (i / 128)).trans hl)).1; linarith
  have hcos : cos y ≤ cos (i / 128) + 1 / 128 := by
    have := (abs_le.1 ((abs_cos_sub_cos_le y (i / 128)).trans hl)).2; linarith
  have hd : (10 : ℝ) ^ 12 / 128 ≤ ((S0 / 128 : ℕ) : ℝ) + 1 := by
    have := le_nat_div_add S0 (b := 128) (by norm_num)
    rw [hS] at this; exact_mod_cast this
  have hsm : ((m1 : ℝ) - m2) / 10 ^ 12 ≤ sin y := by
    have : (m1 : ℝ) - m2 = (S : ℝ) - ((S0 + E + S0 / 128 + 1 : ℕ) : ℝ) := by
      rw [hm1, hm2]
      rcases le_total S (S0 + E + S0 / 128 + 1) with q | q
      · rw [Nat.sub_eq_zero_of_le q, Nat.cast_sub q]; simp
      · rw [Nat.sub_eq_zero_of_le q, Nat.cast_sub q]; simp
    rw [this, div_le_iff₀ (by norm_num)]; push_cast; rw [hS]
    have h5 := t2.2
    rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)] at h5
    have h6 : (E : ℝ) / 10 ^ 12 * 10 ^ 12 = E := by field_simp
    nlinarith
  have hacast : (a : ℝ) / 10 ^ 12 * y ≤ 7 / 10 * y - 1 + sin y / y := coefA hi0' hy h1 h2 hsm
  have hccast : (c : ℝ) / 10 ^ 12 * y ≤ 1 - cos y := by
    refine coefC hy0 h2 (sub_cast_le (mul_nonneg (by linarith [cos_le_one y]) (by norm_num)) ?_)
    push_cast; rw [hS]
    have h5 := t1.1
    have h6 : (C : ℝ) = 10 ^ 12 * ((C : ℝ) / 10 ^ 12) := by field_simp
    have h7 : (E : ℝ) = 10 ^ 12 * ((E : ℝ) / 10 ^ 12) := by field_simp
    rw [h6, h7]; linarith
  clear_value a c
  clear hsm hm1 hm2 ha hc t1 t2 hsin hcos hd hl
  generalize rAnchor i = r at h
  generalize 2 * r * (S0 / 1000) - (21 * S0 * S0 / (20 * a) + 1) = q at h
  have hS3 : ((S0 / 1000 : ℕ) : ℝ) = 10 ^ 9 := by norm_num [S0]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ | ⟨⟨g1, g2⟩, g3⟩
  · have g1' : ((21 * S0 * S0 : ℕ) : ℝ) ≤ ((20 * a * (2 * r * (S0 / 1000) - q) : ℕ) : ℝ) := by
      exact_mod_cast g1
    have g2' : ((a * (r * r) * S0 : ℕ) : ℝ) ≤
        ((c * 1000000 * S0 + a * (2 * r * q) * 1000 : ℕ) : ℝ) := by
      exact_mod_cast g2
    have g3' : ((20 * a * (q * (r * r)) : ℕ) : ℝ) ≤ ((7 * S0 * S0 * 1000000 : ℕ) : ℝ) := by
      exact_mod_cast g3
    have hle : q ≤ 2 * r * (S0 / 1000) := by
      by_contra hcon
      rw [Nat.sub_eq_zero_of_le (by omega : 2 * r * (S0 / 1000) ≤ q)] at g1
      simp [S0] at g1
    push_cast [Nat.cast_sub hle] at g1' g2' g3'
    rw [hS] at g1' g2' g3'
    have hS3' : (((S0 / 1000 : ℕ)) : ℝ) = 10 ^ 9 := hS3
    rw [hS3'] at g1'
    refine cubic_cert (a := a / 10 ^ 12) (c := c / 10 ^ 12) (r := r / 1000) (q := q / 10 ^ 12)
      hy0 hx (by positivity) hacast hccast ?_ ?_ ?_ (by positivity)
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; nlinarith
    · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num)]; nlinarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  · have g1' : (480 : ℝ) ≤ i := by exact_mod_cast g1
    have g2' : ((39 * S0 : ℕ) : ℝ) ≤ ((100 * a : ℕ) : ℝ) := by exact_mod_cast g2
    have g3' : ((7 * S0 : ℕ) : ℝ) ≤ ((20 * c : ℕ) : ℝ) := by exact_mod_cast g3
    push_cast at g2' g3'
    rw [hS] at g2' g3'
    refine cubic_mid (a := a / 10 ^ 12) (c := c / 10 ^ 12) hy0 ?_ ?_ ?_ hacast hccast
    · have : (480 : ℝ) / 128 ≤ y := le_trans (div_le_div_of_nonneg_right g1' (by norm_num)) h1
      linarith
    · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith

/-- The real-part inequality for `0 < s ≤ 3/2`. -/
private lemma hR_all (hk : trigLoop cubicChk 538 0 (2 * S0) S0 0 = true) {s : ℝ} (hs : 0 < s)
    (hs2 : s ≤ 3 / 2) (x : ℝ) (hx : 0 ≤ x) :
    cos (s * x) - x / s * sin (s * x) ≤
      1 - x ^ 2 + 7 / 10 * s * (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [mul_zero, cos_zero, zero_div, zero_mul]
    linarith
  refine hR_of_cubic hs hx0 ?_
  have hy : 0 < s * x := by positivity
  have hxy : 2 / 3 * (s * x) ≤ x := by nlinarith
  rcases le_or_gt (s * x) 1 with h1 | h1
  · exact cubic_small hy h1 hx0
  rcases le_or_gt (21 / 5) (s * x) with h2 | h2
  · exact cubic_large h2 hxy
  have : ∃ i : ℕ, (i : ℝ) / 128 ≤ s * x ∧ s * x ≤ (i + 1 : ℝ) / 128 := by
    refine ⟨⌊s * x * 128⌋₊, ?_, ?_⟩
    · rw [div_le_iff₀ (by norm_num)]; exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ (by norm_num)]; exact (Nat.lt_floor_add_one _).le
  obtain ⟨i, g1, g2⟩ := this
  have hi : i < 538 := by
    have : (i : ℝ) < 538 := by rw [div_le_iff₀ (by norm_num)] at g1; linarith
    exact_mod_cast this
  have hi2 : 127 ≤ i := by
    have : (127 : ℝ) < i + 1 := by rw [le_div_iff₀ (by norm_num)] at g2; linarith
    have : 127 < i + 1 := by exact_mod_cast this
    omega
  obtain ⟨C, S, E, hT, hc⟩ := trigLoop_sound tinv_zero hk i (Nat.zero_le _) (by omega)
  simp only [cubicChk, Bool.or_eq_true, Nat.ble_eq] at hc
  rcases hc with hc | hc
  · exfalso
    have : i = 127 := by omega
    subst this; norm_num at g2; linarith
  · rcases Nat.lt_or_ge i 128 with h128 | h128
    · have : i = 127 := by omega
      subst this; norm_num at g2; linarith
    · exact cubicCell_sound h128 hT hc g1 g2 hx0 hxy

end

/-! ### The grid evaluator -/

section

/-- a grid row: kernel bound, majorant constant, majorant value, Gaussian weight -/
private abbrev Row : Type := ℕ × ℕ × ℕ × ℕ

/-- product of two scaled numbers, rounded up -/
private def mu (a b : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul a b) S0)

/-- parameters of a grid evaluation -/
private structure Par where
  qh : ℕ
  ql : ℕ
  qh2 : ℕ
  ql2 : ℕ
  nF : ℕ
  dF : ℕ
  nG : ℕ
  dG : ℕ

/-- state of the first sweep -/
private structure St where
  i : ℕ
  s : ℕ
  R : ℕ
  Rl : ℕ
  g : ℕ
  gl : ℕ
  J : ℕ
  L : ℕ
  Z0 : ℕ
  Z2 : ℕ
  P2 : ℕ

private def step (nx mv : ℕ → Row → ℕ) (P : Par) (t : St) (w : Row) : St :=
  let s' := nx t.s w
  let m := mv s' w
  let F := m * (3 * (t.i * t.i + t.i) + 1) * P.nF / P.dF + 1
  let G := m * (5 * (t.i * t.i * (t.i * t.i + 2 * (t.i + 1)) + t.i) + 1) * P.nG / P.dG + 1
  let gl' := mu t.gl t.Rl
  { i := t.i + 1, s := s', R := mu t.R P.qh2, Rl := mu t.Rl P.ql2, g := mu t.g t.R, gl := gl',
    J := mu t.J t.R + F, L := mu t.L t.R + G, Z0 := t.Z0 + mu w.1 (t.J + F),
    Z2 := t.Z2 + mu w.1 (t.L + G), P2 := t.P2 + mu w.2.2.2 (t.gl + gl') }

/-- first sweep, with every intermediate value evaluated -/
private def loopA (nx mv : ℕ → Row → ℕ) (P : Par) : List Row → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → St
  | [], i, s, R, Rl, g, gl, J, L, Z0, Z2, P2 => ⟨i, s, R, Rl, g, gl, J, L, Z0, Z2, P2⟩
  | w :: ws, i, s, R, Rl, g, gl, J, L, Z0, Z2, P2 =>
    force (nx s w) fun s' => force (mv s' w) fun m => force (Nat.mul i i) fun i2 =>
    force (Nat.succ
        (Nat.div (Nat.mul (Nat.mul m (Nat.succ (Nat.mul 3 (Nat.add i2 i)))) P.nF) P.dF)) fun F =>
    force (Nat.succ (Nat.div (Nat.mul (Nat.mul m (Nat.succ (Nat.mul 5 (Nat.add (Nat.mul i2
      (Nat.add i2 (Nat.mul 2 (Nat.succ i)))) i)))) P.nG) P.dG)) fun G =>
    force (mu gl Rl) fun gl' => force (Nat.succ i) fun i' => force (mu R P.qh2) fun R' =>
    force (mu Rl P.ql2) fun Rl' => force (mu g R) fun g' => force (Nat.add (mu J R) F) fun J' =>
    force (Nat.add (mu L R) G) fun L' => force (Nat.add Z0 (mu w.1 (Nat.add J F))) fun Z0' =>
    force (Nat.add Z2 (mu w.1 (Nat.add L G))) fun Z2' =>
    force (Nat.add P2 (mu w.2.2.2 (Nat.add gl gl'))) fun P2' =>
    loopA nx mv P ws i' s' R' Rl' g' gl' J' L' Z0' Z2' P2'

/-- second sweep -/
private def loopB (nx qv : ℕ → Row → ℕ) : List Row → ℕ → ℕ → ℕ
  | [], _, A => A
  | w :: ws, s, A => force (nx s w) fun s' => force (Nat.add A (mu w.1 (qv s' w))) fun A' =>
      loopB nx qv ws s' A'

/-- upper bound for the `e`-th power when `e < 2 ^ f` -/
private def pw : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => S0
  | f + 1, q, e => bif Nat.beq e 0 then S0 else force (mu q q) fun q2 =>
      bif Nat.beq (Nat.mod e 2) 0 then pw f q2 (Nat.div e 2) else mu q (pw f q2 (Nat.div e 2))

/-- Newton step for the square root, an upper bound whenever `r > 0` -/
private def nw (q r : ℕ) : ℕ := Nat.succ (Nat.div (Nat.add (Nat.div (Nat.mul q S0) r) r) 2)

private def mpow (e q r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod e 2) 0 then pw 5 q (Nat.div e 2) else mu r (pw 5 q (Nat.div e 2))

/-- squared modulus bound, `H2 = (10^4 H)^2` -/
private def qP (H2 : ℕ) (w : Row) : ℕ :=
  Nat.sub (Nat.add S0 w.2.1) (Nat.div (Nat.mul w.2.2.1 200000000) H2)
private def nxP (H2 s : ℕ) (w : Row) : ℕ := nw (qP H2 w) s
private def mvP (H2 e s : ℕ) (w : Row) : ℕ := force (qP H2 w) fun q => mpow e q s

/-- `e^{-z} ≤ 1 - z + z²/2` -/
private def ex (z : ℕ) : ℕ := S0 + z * z / (2 * S0) + 1 - z
private def sq8 : ℕ → ℕ → ℕ
  | 0, y => y
  | f + 1, y => force (mu y y) fun y' => sq8 f y'
private def expU (x : ℕ) : ℕ := bif Nat.ble 28000000000000 x then 1 else
  force (x / 256) fun z => force (ex z) fun y => sq8 8 y
private def mvE (num den _s : ℕ) (w : Row) : ℕ := expU (Nat.div (Nat.mul num w.2.2.1) den)
private def nxE (_s : ℕ) (_w : Row) : ℕ := 0

/-- first sweep from the initial state; the parameters are evaluated first -/
private def runA (nx mv : ℕ → Row → ℕ) (lh ll nF dF nG dG : ℕ) (ws : List Row) : St :=
  force (ex lh) fun qh => force (ex ll) fun ql => force (mu qh qh) fun qh2 =>
      force (mu ql ql) fun ql2 =>
  force nF fun nF => force dF fun dF => force nG fun nG => force dG fun dG =>
  loopA nx mv ⟨qh, ql, qh2, ql2, nF, dF, nG, dG⟩ ws 0 S0 qh ql S0 S0 0 0 0 0 0

/-- tail term with `z = u/v` -/
private def tlU (g u v : ℕ) : ℕ :=
  318310 * (g * (u * u * v + 5 * (u * v * v) + 2 * (v * v * v))) /
    (2000000 * (u * (u * u + 6 * (u * v) + 6 * (v * v)))) + 1

/-- one cell for fixed `n`: third moments in `[bl, bh]` (units `10^{-4}`), `t₀ = k/400` -/
private def cellP (ws : List Row) (n rn bl bh k : ℕ) : Bool :=
  force (bl + 10000) fun Hl => force (bh + 10000) fun Hh => force (Hl * Hl) fun Hl2 =>
  force (Hh * Hh) fun H2 =>
  let A := runA (nxP H2) (mvP H2 (n - 1)) (100000000 * (15129 * (n * S0)) / (128000000 * H2))
    (100000000 * (15129 * (n * S0)) / (128000000 * Hl2)) (1860867 * n * rn) (1536000000000 * Hl ^ 3)
    (2815305684300000000 * n * n * rn) (163840000000000000000 * Hl ^ 5) (ws.take k)
  force A.s fun s => force A.g fun g => force A.P2 fun P2 =>
  force (A.Z0 / 400 + 1) fun z0 => force (A.Z2 / 400 + 1) fun z2 =>
  force (loopB (nxP H2) (mvP H2 n) (ws.drop k) s 0) fun S3 =>
  force ((P2 / 2 + 1 + S3) / 400 + 1 +
      (100000000 * (15129 * (n * (k * S0))) / (307200000000 * Hl2) + 1) +
    tlU g (100000000 * (15129 * (n * (k * k)))) (128000000 * H2)) fun tot =>
  force (43950000 * bl - (rn * tot / S0 + 1)) fun X => force (bh - 10000) fun e =>
  Nat.ble 1 X && Nat.ble (z0 * (9 * n * (25 * (e * (e + 27500)) + 49 * (e * e)) * z0 +
    (207 * (e * (e + 27500)) + 10000000000) * z2)) (90000000000 * (n * (X * X))) &&
  Nat.ble (410000 * k) (4000 * Hl) && Nat.ble 1 k && Nat.ble k 200

/-- consecutive cells `(bh, k)` starting at `bl` reach `lim` -/
private def coverP (ws : List Row) (n rn lim : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | bl, [] => Nat.ble lim bl
  | bl, c :: cs => Nat.ble bl c.1 && cellP ws n rn bl c.1 c.2 && coverP ws n rn lim c.1 cs

/-- closing inequalities of the large-`n` range -/
private def finE (A z0 z2 ah e : ℕ) : Bool :=
  force (ah * ah * z2 / 100000000 + 1) fun w =>
  (Nat.ble (128 * A + 52 * z0 + w) 42192000000000 && Nat.ble (2 * A + z0) 879000000000) &&
  (Nat.ble 20000 e || (Nat.ble A 439500000000 &&
    Nat.ble (A * (20000 + e) + 1) (439500000000 * (10000 + e)) &&
    (let xn : ℤ := 439500000000 * (10000 + e) - A * (20000 + e)
     let c1 : ℤ := 439500000000 - A
     let p0 : ℤ := 360000 * xn ^ 2 - 36 * z0 ^ 2 * (7400 * e ^ 2 + 68750000 * e) -
       z0 * w * (1000000000000 + 471600000 * e)
     let p1 : ℤ := 7200000000 * xn * c1 - 36 * z0 ^ 2 * (148000000 * e + 687500000000) -
       4716000000000 * z0 * w
     let p2 : ℤ := 36000000000000 * c1 ^ 2 - 26640000000000 * z0 ^ 2
     decide (0 ≤ p0) && decide (0 ≤ p2) && (decide (0 ≤ p1) || decide (p1 ^ 2 ≤ 4 * p0 * p2)))))

/-- one cell of the large-`n` range: `a ∈ [al, ah]` (units `10^{-4}`), `t₀ = k/800` -/
private def cellE (ws : List Row) (al ah k : ℕ) : Bool :=
  force (al * al) fun al2 => force (ah * ah) fun ah2 =>
  let A := runA nxE (mvE 2100000000 (22 * ah2)) (1512900000000 * S0 / (512000000 * ah2))
    (1512900000000 * S0 / (512000000 * al2)) 1860867000000000000 (12288000000000 * al ^ 3)
    2815305684300000000000000000000 (5242880000000000000000 * al ^ 5) (ws.take k)
  force A.g fun g => force A.P2 fun P2 =>
  force (A.Z0 / 800 + 1) fun z0 => force (A.Z2 / 800 + 1) fun z2 =>
  force (loopB nxE (mvE 100000000 ah2) (ws.drop k) 0 0) fun S3 =>
  force ((P2 / 2 + 1 + S3) / 800 + 1 + (1512900000000 * (k * S0) / (2457600000000 * al2) + 1) +
    tlU g (1512900000000 * (k * k)) (512000000 * ah2)) fun tot =>
  force (10000 * tot / al + 1) fun a => finE a z0 z2 ah (4690 * al / 1000 - 20000) &&
    Nat.ble 1 k && Nat.ble k 400

private def coverE (ws : List Row) (lim : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | al, [] => Nat.ble lim al
  | al, c :: cs => Nat.ble al c.1 && cellE ws al c.1 c.2 && coverE ws lim c.1 cs

end

/-! ### Certificate data -/

section

/-- a grid certificate: the row of each cell and the majorant which proves it -/
private structure GridCert where
  /-- bounds on each cell -/
  rows : List Row
  /-- position in `duals` of the majorant used on each cell -/
  idx : List ℕ


set_option maxRecDepth 100000 in
/-- certificate for the grid of 400 cells -/
private def gridP : GridCert where
  rows := [
    (131143700411393, 0, 0, 1000000020000), (127325276923209, 0, 117834871, 997503438421),
    (63664556406847, 0, 469897723, 995013659921), (42445137106847, 0, 1054025909, 992530634600),
    (31836023987713, 0, 1868056785, 990054313551), (25471018206854, 0, 2909827706, 987584648842),
    (21228053620756, 0, 4177176026, 985121593507), (18197673428656, 0, 5667939100, 982665101531),
    (15925149333403, 0, 7379954283, 980215127840), (14157854595035, 0, 9311058931, 977771628288),
    (12744213252164, 0, 11459090398, 975334559646), (11587767949846, 0, 13821886038, 972903879587),
    (10624213853477, 0, 16397283208, 970479546678), (9809032294718, 0, 19183119261, 968061520366),
    (9110424283418, 0, 22177231553, 965649760968), (8505070614744, 0, 25377457438, 963244229655),
    (7975481936128, 0, 28781634271, 960844888446), (7508284084665, 0, 32387599408, 958451700195),
    (7093074978713, 0, 36193190203, 956064628576), (6721642491068, 0, 40196244011, 953683638076),
    (6387416960169, 0, 44394598186, 951308693981), (6085080126672, 0, 48786090085, 948939762367),
    (5810280723660, 1902591823, 58440052643, 946576810087),
    (5559424260711, 1902591823, 63658683982, 944219804760),
    (5329515361932, 1902591823, 69080626592, 941868714761),
    (5118037942863, 1902591823, 74703443671, 939523509208),
    (4922863038848, 1902591823, 80524698419, 937184157957),
    (4742177115990, 1902591823, 86541954034, 934850631580),
    (4574425744035, 1902591823, 92752773714, 932522901367),
    (4418268923134, 1902591823, 99154720660, 930200939306),
    (4272545345249, 1902591823, 105745358070, 927884718074),
    (4136243572701, 1902591823, 112522249142, 925574211032),
    (4008478620737, 1902591823, 119482957076, 923269392206),
    (3888472797802, 1902591823, 126625045071, 920970236282),
    (3775539926944, 1902591823, 133946076325, 918676718594),
    (3669072272113, 1902591823, 141443614038, 916388815113),
    (3568529643405, 1902591823, 149115221408, 914106502438),
    (3473430269026, 1902591823, 156958461634, 911829757783),
    (3383343108521, 1902591823, 164970897915, 909558558969),
    (3297881348573, 1902591823, 173150093451, 907292884413),
    (3216696874446, 1902591823, 181493611439, 905032713117),
    (3139475550468, 1902591823, 189999015080, 902778024658),
    (3065933174737, 1902591823, 198663867571, 900528799179),
    (2995811998287, 1902591823, 207485732112, 898285017376),
    (2928877718904, 1902591823, 216462171902, 896046660492),
    (2864916875778, 1902591823, 225590750139, 893813710300),
    (2803734583969, 1902591823, 234869030022, 891586149103),
    (2745152558101, 1902591823, 244294574751, 889363959713),
    (2689007383083, 1902591823, 253864947524, 887147125448),
    (2635148996591, 1902591823, 263577711541, 884935630121),
    (2583439353640, 1902591823, 273430429999, 882729458026),
    (2533751248271, 7132621312, 296749077706, 880528593933),
    (2485967271198, 7132621312, 307328012255, 878333023074),
    (2439978885454, 7132621312, 318044077764, 876142731136),
    (2395685604747, 7132621312, 328894672809, 873957704249),
    (2352994261446, 7132621312, 339877195969, 871777928977),
    (2311818353002, 7132621312, 350989045819, 869603392305),
    (2272077457164, 7132621312, 362227620938, 867434081635),
    (2233696707691, 7132621312, 373590319903, 865269984772),
    (2196606323382, 7132621312, 385074541290, 863111089912),
    (2160741184207, 7132621312, 396677683677, 860957385636),
    (2126040449125, 7132621312, 408397145641, 858808860900),
    (2092447210890, 7132621312, 420230325759, 856665505021),
    (2059908183737, 7132621312, 432174622608, 854527307671),
    (2028373420344, 7132621312, 444227434765, 852394258866),
    (1997796054924, 7132621312, 456386160808, 850266348953),
    (1968132069670, 7132621312, 468648199314, 848143568606),
    (1939340082118, 7132621312, 481010948859, 846025908808),
    (1911381151277, 7132621312, 493471808022, 843913360850),
    (1884218600610, 7132621312, 506028175378, 841805916313),
    (1857817856194, 7132621312, 518677449506, 839703567063),
    (1832146298560, 7132621312, 531417028983, 837606305237),
    (1807173126874, 7132621312, 544244312385, 835514123236),
    (1782869234286, 7132621312, 557156698289, 833427013715),
    (1759207093389, 7132621312, 570151585274, 831344969570),
    (1736160650836, 7132621312, 583226371915, 829267983930),
    (1713705230285, 13574713209, 612865047463, 827196050147),
    (1691817442899, 13574713209, 626418549909, 825129161782),
    (1670475104743, 13574713209, 640044105463, 823067312602),
    (1649657160442, 13574713209, 653739001396, 821010496562),
    (1629343612581, 13574713209, 667500524976, 818958707798),
    (1609515456319, 13574713209, 681325963472, 816911940620),
    (1590154618801, 13574713209, 695212604153, 814870189495),
    (1571243902948, 13574713209, 709157734287, 812833449040),
    (1552766935257, 13574713209, 723158641143, 810801714013),
    (1534708117294, 13574713209, 737212611990, 808774979300),
    (1517052580568, 13574713209, 751316934096, 806753239904),
    (1499786144521, 13574713209, 765468894731, 804736490937),
    (1482895277377, 13574713209, 779665781164, 802724727607),
    (1466367059642, 13574713209, 793904880663, 800717945210),
    (1450189150024, 13574713209, 808183480496, 798716139115),
    (1434349753618, 13574713209, 822498867933, 796719304756),
    (1418837592150, 13574713209, 836848330243, 794727437623),
    (1403641876153, 13574713209, 851229154694, 792740533247),
    (1388752278913, 13574713209, 865638628555, 790758587191),
    (1374158912068, 13574713209, 880074039094, 788781595039),
    (1359852302727, 13574713209, 894532673581, 786809552385),
    (1345823372007, 13574713209, 909011819285, 784842454821),
    (1332063414887, 13574713209, 923508763474, 782880297928),
    (1318564081279, 13574713209, 938020793416, 780923077260),
    (1305317358241, 13574713209, 952545196382, 778970788340),
    (1292315553243, 21837454539, 988039541617, 777023426641),
    (1279551278421, 21837454539, 1002823898532, 775080987580),
    (1267017435748, 21837454539, 1017609752065, 773143466502),
    (1254707203060, 21837454539, 1032394289277, 771210858673),
    (1242614020880, 21837454539, 1047174697224, 769283159266),
    (1230731579998, 21837454539, 1061948162968, 767360363348),
    (1219053809733, 21837454539, 1076711873566, 765442465869),
    (1207574866859, 21837454539, 1091463016078, 763529461653),
    (1196289125138, 21837454539, 1106198777563, 761621345382),
    (1185191165423, 21837454539, 1120916345080, 759718111585),
    (1174275766299, 21837454539, 1135612905687, 757819754627),
    (1163537895225, 21837454539, 1150285646444, 755926268695),
    (1152972700146, 21837454539, 1164931754411, 754037647789),
    (1142575501547, 21837454539, 1179548416645, 752153885704),
    (1132341784924, 21837454539, 1194132820206, 750274976024),
    (1122267193646, 21837454539, 1208682152153, 748400912104),
    (1112347522176, 21837454539, 1223193599545, 746531687060),
    (1102578709648, 21837454539, 1237664349441, 744667293755),
    (1092956833760, 21837454539, 1252091588900, 742807724789),
    (1083478104977, 21837454539, 1266472504981, 740952972480),
    (1074138861019, 21837454539, 1280804284743, 739103028858),
    (1064935561625, 21837454539, 1295084115246, 737257885646),
    (1055864783569, 21837454539, 1309309183547, 735417534252),
    (1046923215917, 21837454539, 1323476676707, 733581965750),
    (1038107655516, 21837454539, 1337583781784, 731751170870),
    (1029415002694, 21837454539, 1351627685837, 729925139984),
    (1020842257168, 21837454539, 1365605575925, 728103863091),
    (1012386514140, 21837454539, 1379514639108, 726287329807),
    (1004044960576, 21837454539, 1393352062444, 724475529343),
    (995814871660, 21837454539, 1407115032992, 722668450501),
    (987693607406, 21837454539, 1420800737812, 720866081652),
    (979678609428, 21837454539, 1434406363962, 719068410725),
    (971767397856, 21837454539, 1447929098502, 717275425192),
    (963957568387, 21837454539, 1461366128489, 715487112054),
    (956246789471, 21837454539, 1474714640985, 713703457826),
    (948632799619, 21837454539, 1487971823047, 711924448522),
    (941113404831, 21837454539, 1501134861734, 710150069641),
    (933686476137, 21837454539, 1514200944106, 708380306148),
    (926349947237, 21837454539, 1527167257221, 706615142465),
    (919101812255, 21837454539, 1540030988139, 704854562453),
    (911940123577, 21837454539, 1552789323919, 703098549393),
    (904862989788, 21837454539, 1565439451619, 701347085978),
    (897868573692, 21837454539, 1577978558299, 699600154289),
    (890955090415, 21837454539, 1590403831018, 697857735785),
    (884120805590, 28078544430, 1618518028663, 696119811286),
    (877364033613, 28078544430, 1630711471237, 694386360953),
    (870683135971, 28078544430, 1642778248158, 692657364277),
    (864076519640, 28078544430, 1654715486113, 690932800061),
    (857542635545, 21837454539, 1650724232258, 689212646401),
    (851079977085, 21837454539, 1662407429448, 687496880671),
    (844687078712, 21837454539, 1673957102090, 685785479507),
    (838362514572, 21837454539, 1685370437243, 684078418790),
    (832104897194, 21837454539, 1696644621967, 682375673625),
    (825912876235, 21837454539, 1707776843319, 680677218330),
    (819785137269, 21837454539, 1718764288359, 678983026413),
    (813720400626, 21837454539, 1729604144146, 677293070557),
    (807717420275, 21837454539, 1740293597739, 675607322604),
    (801774982748, 21837454539, 1750829836197, 673925753531),
    (795891906108, 21837454539, 1761210046579, 672248333439),
    (790067038949, 21837454539, 1771431415944, 670575031530),
    (784299259442, 21837454539, 1781491131352, 668905816090),
    (778587474411, 21837454539, 1791386379860, 667240654470),
    (772930618444, 21837454539, 1801114348529, 665579513069),
    (767327653035, 21837454539, 1810672224417, 663922357313),
    (761777565764, 21837454539, 1820057194583, 662269151637),
    (756279369496, 21837454539, 1829266446087, 660619859463),
    (750832101619, 21837454539, 1838297165986, 658974443187),
    (745434823305, 21837454539, 1847146541342, 657332864150),
    (740086618791, 21837454539, 1855811759211, 655695082629),
    (734786594701, 21837454539, 1864290006654, 654061057806),
    (729533879376, 21837454539, 1872578470729, 652430747756),
    (724327622235, 21837454539, 1880674338496, 650804109424),
    (719166993157, 21837454539, 1888574797013, 649181098603),
    (714051181888, 21837454539, 1896277033339, 647561669916),
    (708979397460, 21837454539, 1903778234534, 645945776790),
    (703950867637, 21837454539, 1911075587657, 644333371444),
    (698964838376, 21837454539, 1918166279766, 642724404856),
    (694020573312, 21837454539, 1925047497921, 641118826753),
    (689117353250, 21837454539, 1931716429180, 639516585580),
    (684254475685, 21837454539, 1938170260603, 637917628483),
    (679431254329, 21837454539, 1944406179248, 636321901287),
    (674647018662, 21837454539, 1950421372176, 634729348472),
    (669901113490, 21837454539, 1956213026443, 633139913151),
    (665192898523, 21837454539, 1961778329111, 631553537046),
    (660521747962, 21837454539, 1967114467238, 629970160469),
    (655887050107, 21837454539, 1972218627882, 628389722295),
    (651288206969, 21837454539, 1977087998103, 626812159939),
    (646724633899, 21837454539, 1981719764960, 625237409336),
    (642195759229, 13574713209, 1965214864351, 623665404911),
    (637701023924, 13574713209, 1969744205027, 622096079563),
    (633239881244, 13574713209, 1974039060185, 620529364635),
    (628811796420, 13574713209, 1978096717093, 618965189888),
    (624416246333, 13574713209, 1981914463022, 617403483485),
    (620052719214, 13574713209, 1985489585238, 615844171958),
    (615720714342, 13574713209, 1988819371012, 614287180184),
    (611419741762, 13574713209, 1991901107611, 612732431365),
    (607149322003, 13574713209, 1994732082305, 611179846996),
    (602908985811, 13574713209, 1997309582363, 609629346844),
    (598698273886, 13574713209, 1999630895052, 608080848919),
    (594516736632, 13574713209, 2001693307643, 606534269451),
    (592886073169, 13574713209, 2003494107404, 0), (588690842416, 13574713209, 2005030581603, 0),
    (584518982595, 13574713209, 2006300017510, 0), (580370260075, 13574713209, 2007299702392, 0),
    (576244442565, 13574713209, 2008026923520, 0), (572141299126, 13574713209, 2008478968162, 0),
    (568060600167, 13574713209, 2008546677061, 0), (564002117454, 13574713209, 2008156915856, 0),
    (559965624114, 7132621312, 1991232932764, 0), (555950894634, 7132621312, 1990939217489, 0),
    (551957704871, 7132621312, 1990369006940, 0), (547985832048, 7132621312, 1989519699695, 0),
    (544035054764, 7132621312, 1988388694331, 0), (540105152995, 7132621312, 1986973389425, 0),
    (536195908094, 7132621312, 1985271183554, 0), (532307102798, 7132621312, 1983279475296, 0),
    (528438521228, 7132621312, 1980995663227, 0), (524589948891, 7132621312, 1978417145924, 0),
    (520761172687, 7132621312, 1975541321965, 0), (516951980905, 7132621312, 1972365589928, 0),
    (513162163229, 7132621312, 1968887348388, 0), (509391510739, 7132621312, 1965103995923, 0),
    (505639815913, 7132621312, 1961012931111, 0), (501906872626, 7132621312, 1956611552528, 0),
    (498192476157, 7132621312, 1951897258752, 0), (494496423185, 7132621312, 1946867448360, 0),
    (490818511792, 7132621312, 1941519519928, 0), (487158541463, 1902591823, 1923235540626, 0),
    (483516313091, 1902591823, 1918584568903, 0), (479891628972, 1902591823, 1913632490626, 0),
    (476284292807, 1902591823, 1908376868992, 0), (472694109706, 1902591823, 1902815267201, 0),
    (469120886182, 1902591823, 1896945248451, 0), (465564430158, 1902591823, 1890764375942, 0),
    (462024550961, 1902591823, 1884270212872, 0), (458501059322, 1902591823, 1877460322440, 0),
    (454993767381, 1902591823, 1870332267846, 0), (451502488680, 1902591823, 1862883612287, 0),
    (448027038165, 1902591823, 1855111918964, 0), (444567232185, 1902591823, 1847014751074, 0),
    (441122888491, 1902591823, 1838589671817, 0), (437693826233, 1902591823, 1829834244392, 0),
    (434279865960, 1902591823, 1820746031998, 0), (430880829619, 1902591823, 1811322597833, 0),
    (427496540551, 1902591823, 1801561505097, 0), (424126823491, 1902591823, 1791460316987, 0),
    (420771504563, 1902591823, 1781016596705, 0), (417430411282, 1902591823, 1770227907447, 0),
    (414103372548, 0, 1755318724447, 0), (410790218645, 0, 1746681225248, 0),
    (407490781237, 0, 1737737292752, 0), (404204893366, 0, 1728484764313, 0),
    (400932389449, 0, 1718921477286, 0), (397673105274, 0, 1709045269027, 0),
    (394426877998, 0, 1698853976889, 0), (391193546140, 0, 1688345438229, 0),
    (387972949581, 0, 1677517490400, 0), (384764929559, 0, 1666367970757, 0),
    (381569328664, 0, 1654894716657, 0), (378385990835, 0, 1643095565452, 0),
    (375214761355, 0, 1630968354499, 0), (372055486844, 0, 1618613211519, 0),
    (368908015262, 0, 1607038672485, 0), (365772195895, 0, 1595148025090, 0),
    (362647879355, 0, 1582939211245, 0), (359534917575, 0, 1570410172858, 0),
    (356433163803, 0, 1557558851838, 0), (353342472596, 0, 1544383190093, 0),
    (350262699814, 0, 1530965042237, 0), (347193702618, 0, 1518400050377, 0),
    (344135339460, 0, 1505523250423, 0), (341087470079, 0, 1492332687622, 0),
    (338049955494, 0, 1478826407226, 0), (335022658000, 0, 1465002454482, 0),
    (332005441160, 0, 1450858874640, 0), (328998169797, 0, 1437159658946, 0),
    (326000709993, 0, 1423739414944, 0), (323012929076, 0, 1410013345101, 0),
    (320034695617, 0, 1395979600476, 0), (317065879420, 0, 1381636332131, 0),
    (314106351520, 0, 1366981691125, 0), (311155984171, 0, 1352107381914, 0),
    (308214650841, 0, 1338272972032, 0), (305282226205, 0, 1324142073316, 0),
    (302358586137, 0, 1309712944532, 0), (299443607701, 0, 1294983844446, 0),
    (296537169145, 0, 1279953031824, 0), (293639149894, 0, 1264618765435, 0),
    (290749430540, 0, 1249841126305, 0), (287867892835, 0, 1235439502242, 0),
    (284994419682, 0, 1220750409710, 0), (282128895131, 0, 1205772216507, 0),
    (279271204364, 0, 1190503290431, 0), (276421233692, 0, 1174941999282, 0),
    (273578870544, 0, 1159187149425, 0), (270744003460, 0, 1144651061528, 0),
    (267916522080, 0, 1129839490240, 0), (265096317139, 0, 1114750913154, 0),
    (262283280456, 0, 1099383807862, 0), (259477304922, 0, 1083736651958, 0),
    (256678284498, 0, 1067807923036, 0), (253886114201, 0, 1052540865415, 0),
    (251100690095, 0, 1037745070189, 0), (248321909286, 0, 1022685486717, 0),
    (245549669907, 0, 1007360702602, 0), (242783871113, 0, 991769305441, 0),
    (240024413070, 0, 975909882837, 0), (237271196945, 0, 959885431835, 0),
    (234524124898, 0, 945243135957, 0), (231783100071, 0, 930351283768, 0),
    (229048026580, 0, 915208572551, 0), (226318809505, 0, 899813699589, 0),
    (223595354877, 0, 884165362163, 0), (220877569673, 0, 868262257554, 0),
    (218165361804, 0, 853114386953, 0), (215458640105, 0, 838527062548, 0),
    (212757314324, 0, 823704120123, 0), (210061295116, 0, 808644365796, 0),
    (207370494028, 0, 793346605686, 0), (204684823491, 0, 777809645911, 0),
    (202004196811, 0, 762137792259, 0), (199328528158, 0, 747988568832, 0),
    (196657732556, 0, 733619748228, 0), (193991725871, 0, 719030244055, 0),
    (191330424803, 0, 704218969922, 0), (188673746874, 0, 689184839439, 0),
    (186021610421, 0, 673926766214, 0), (183373934581, 0, 659502123754, 0),
    (180730639282, 0, 645717180542, 0), (178091645236, 0, 631728336624, 0),
    (175456873923, 0, 617534611276, 0), (172826247585, 0, 603135023771, 0),
    (170199689214, 0, 588528593384, 0), (167577122539, 0, 573818272851, 0),
    (164958472021, 0, 560741154970, 0), (162343662836, 0, 547477446906, 0),
    (159732620868, 0, 534026271318, 0), (157125272700, 0, 520386750868, 0),
    (154521545598, 0, 506558008217, 0), (151921367506, 0, 492539166025, 0),
    (149324667030, 0, 479413242382, 0), (146731373434, 0, 466992055177, 0),
    (144141416620, 0, 454401210528, 0), (141554727127, 0, 441639931776, 0),
    (138971236114, 0, 428707442261, 0), (136390875350, 0, 415602965323, 0),
    (133813577206, 0, 402425837431, 0), (131239274641, 0, 390956377434, 0),
    (128667901192, 0, 379335336169, 0), (126099390967, 0, 367562034547, 0),
    (123533678626, 0, 355635793483, 0), (120970699379, 0, 343555933890, 0),
    (118410388968, 0, 331321776680, 0), (115852683663, 0, 320018657963, 0),
    (113297520244, 0, 309467574284, 0), (110744835995, 0, 298782536677, 0),
    (108194568691, 0, 287962960153, 0), (105646656588, 0, 277008259722, 0),
    (103101038413, 0, 265917850393, 0), (100557653350, 0, 254785739566, 0),
    (98016441032, 0, 245394528973, 0), (95477341530, 0, 235887674421, 0),
    (92940295339, 0, 226264681203, 0), (90405243371, 0, 216525054614, 0),
    (87872126942, 0, 206668299946, 0), (85340887761, 0, 196693922493, 0),
    (82811467919, 0, 187665472979, 0), (80283809881, 0, 179415532178, 0),
    (77757856471, 0, 171067725391, 0), (75233550861, 0, 162621644077, 0),
    (72710836565, 0, 154076879693, 0), (70189657423, 0, 145433023699, 0),
    (67669957592, 0, 136777709489, 0), (65151681536, 0, 129851510881, 0),
    (62634774012, 0, 122845467232, 0), (60119180063, 0, 115759251772, 0),
    (57604845006, 0, 108592537736, 0), (55091714417, 0, 101344998356, 0),
    (52579734126, 0, 94016306864, 0), (50068850203, 0, 87624213872, 0),
    (47559008945, 0, 82013887173, 0), (45050156872, 0, 76341114904, 0),
    (42542240709, 0, 70605647445, 0), (40035207376, 0, 64807235179, 0),
    (37529003981, 0, 58945628486, 0), (35023577807, 0, 53101782395, 0),
    (32518876300, 0, 48928027034, 0), (30014847058, 0, 44709060476, 0),
    (27511437824, 0, 40444705422, 0), (25008596469, 0, 36134784573, 0),
    (22506270985, 0, 31779120632, 0), (20004409475, 0, 27377536298, 0),
    (17502960137, 0, 23878930152, 0), (15001871259, 0, 21140570705, 0),
    (12501091206, 0, 18373522995, 0), (10000568405, 0, 15577677051, 0),
    (7500251342, 0, 12752922902, 0), (5000088542, 0, 9899150574, 0), (2500028568, 0, 7091094854, 0)]
  idx := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 29, 29, 29, 29, 29, 29,
    29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 28, 28,
    28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 27,
    27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27,
    26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26,
    26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 25, 25, 25, 25,
    26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26,
    26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27,
    27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28,
    28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29,
    29, 29, 29, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2,
    2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7,
    7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11,
    12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15,
    15, 15, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 19, 19,
    19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22]
set_option maxRecDepth 100000 in
/-- certificate for the grid of 800 cells -/
private def gridE : GridCert where
  rows := [
    (262287400802787, 0, 0, 1000000020000), (254648613175126, 0, 29503773, 998750875668),
    (127325276923209, 0, 117834871, 997503438421), (84884588152347, 0, 264722965, 996257701928),
    (63664556406847, 0, 469897723, 995013659921), (50932783616054, 0, 733088814, 993771306193),
    (42445137106847, 0, 1054025909, 992530634600), (36382702891131, 0, 1432438676, 991291639060),
    (31836023987713, 0, 1868056785, 990054313551), (28299846529587, 0, 2360609905, 988818652112),
    (25471018206854, 0, 2909827706, 987584648842), (23156623922584, 0, 3515439856, 986352297901),
    (21228053620756, 0, 4177176026, 985121593507), (19596269578215, 0, 4894765884, 983892529938),
    (18197673428656, 0, 5667939100, 982665101531), (16985626377002, 0, 6496425343, 981439302681),
    (15925149333403, 0, 7379954283, 980215127840), (14989493588164, 0, 8318255590, 978992571520),
    (14157854595035, 0, 9311058931, 977771628288), (13413807717674, 0, 10358093977, 976552292770),
    (12744213252164, 0, 11459090398, 975334559646), (12138434300246, 0, 12613777862, 974118423654),
    (11587767949846, 0, 13821886038, 972903879587), (11085024843291, 0, 15083144597, 971690922294),
    (10624213853477, 0, 16397283208, 970479546678), (10200302437745, 0, 17764031539, 969269747698),
    (9809032294718, 0, 19183119261, 968061520366), (9446775986280, 0, 20654276042, 966854859749),
    (9110424283418, 0, 22177231553, 965649760968), (8797296819817, 0, 23751715461, 964446219194),
    (8505070614744, 0, 25377457438, 963244229655), (8231722430203, 0, 27054187151, 962043787629),
    (7975481936128, 0, 28781634271, 960844888446), (7734793390991, 0, 30559528467, 959647527491),
    (7508284084665, 0, 32387599408, 958451700195), (7294738191068, 0, 34265576763, 957257402045),
    (7093074978713, 0, 36193190203, 956064628576), (6902330554670, 0, 38170169395, 954873375375),
    (6721642491068, 0, 40196244011, 953683638076), (6550236816748, 0, 42271143718, 952495412367),
    (6387416960169, 0, 44394598186, 951308693981), (6232554310422, 0, 46566337086, 950123478704),
    (6085080126672, 0, 48786090085, 948939762367), (5944478576518, 0, 51053586854, 947757540852),
    (5810280723660, 0, 53368557061, 946576810087), (5682059317221, 0, 55730730377, 945397566049),
    (5559424260711, 0, 58139836470, 944219804760), (5442018659428, 0, 60595605010, 943043522292),
    (5329515361932, 0, 63097765666, 941868714761), (5221613925014, 0, 65646048108, 940695378330),
    (5118037942863, 0, 68240182005, 939523509208), (5018532690453, 0, 70879897026, 938353103651),
    (4922863038848, 0, 73564922841, 937184157957), (4830811606504, 0, 76294989119, 936016668470),
    (4742177115990, 0, 79069825529, 934850631580), (4656772929967, 0, 81889161741, 933686043720),
    (4574425744035, 0, 84752727424, 932522901367), (4494974417166, 0, 87660252248, 931361201041),
    (4418268923134, 0, 90611465881, 930200939306), (4344169408576, 0, 93606097994, 929042112767),
    (4272545345249, 0, 96643878255, 927884718074), (4203274765663, 0, 99724536334, 926728751918),
    (4136243572701, 0, 102847801901, 925574211032), (4071344914972, 0, 106013404624, 924421092189),
    (4008478620737, 0, 109221074173, 923269392206), (3947550684081, 0, 112470540218, 922119107938),
    (3888472797802, 0, 115761532427, 920970236282), (3831161928124, 0, 119093780470, 919822774175),
    (3775539926944, 0, 122467014017, 918676718594), (3721533177786, 0, 125880962736, 917532066555),
    (3669072272113, 0, 129335356298, 916388815113), (3618091712982, 0, 132829924371, 915246961363),
    (3568529643405, 0, 136364396626, 914106502438), (3520327597027, 0, 139938502730, 912967435508),
    (3473430269026, 0, 143551972354, 911829757783), (3427785305338, 0, 147204535167, 910693466509),
    (3383343108521, 0, 150895920839, 909558558969), (3340056658748, 0, 154625859038, 908425032485),
    (3297881348573, 0, 158394079434, 907292884413), (3256774830240, 0, 162200311696, 906162112148),
    (3216696874446, 0, 166044285495, 905032713117), (3177609239571, 0, 169925730498, 903904684787),
    (3139475550468, 0, 173844376376, 902778024658), (3102261186022, 0, 177799952798, 901652730266),
    (3065933174737, 0, 181792189434, 900528799179), (3030460097696, 0, 185820815951, 899406229003),
    (2995811998287, 0, 189885562021, 898285017376), (2961960298158, 0, 193986157312, 897165161971),
    (2928877718904, 0, 198122331494, 896046660492), (2896538209029, 0, 202293814236, 894929510678),
    (2864916875778, 0, 206500335207, 893813710300), (2833989921469, 0, 210741624077, 892699257163),
    (2803734583969, 0, 215017410515, 891586149103), (2774129081018, 0, 219327424190, 890474383986),
    (2745152558101, 0, 223671394773, 889363959713), (2716785039613, 0, 228049051931, 888254874213),
    (2689007383083, 0, 232460125335, 887147125448), (2661801236220, 0, 236904344655, 886040711410),
    (2635148996591, 0, 241381439558, 884935630121), (2609033773753, 0, 245891139715, 883831879632),
    (2583439353640, 0, 250433174795, 882729458026), (2558350165079, 0, 255007274468, 881628363413),
    (2533751248271, 0, 259613168402, 880528593933), (2509628225107, 0, 264250586267, 879430147754),
    (2485967271198, 0, 268919257733, 878333023074), (2462755089504, 0, 273618912468, 877237218117),
    (2439978885454, 0, 278349280143, 876142731136), (2417626343462, 0, 283110090426, 875049560411),
    (2395685604747, 0, 287901072988, 873957704249), (2374145246375, 0, 292721957496, 872867160984),
    (2352994261446, 0, 297572473621, 871777928977), (2332222040344, 0, 302452351032, 870690006613),
    (2311818353002, 0, 307361319399, 869603392305), (2291773332103, 0, 312299108390, 868518084492),
    (2272077457164, 0, 317265447675, 867434081635), (2252721539454, 0, 322260066924, 866351382225),
    (2233696707691, 0, 327282695805, 865269984772), (2214994394469, 0, 332333063989, 864189887814),
    (2196606323382, 0, 337410901144, 863111089912), (2178524496792, 0, 342515936940, 862033589650),
    (2160741184207, 0, 347647901046, 860957385636), (2143248911245, 0, 352806523132, 859882476501),
    (2126040449125, 0, 357991532867, 858808860900), (2109108804688, 0, 363202659920, 857736537507),
    (2092447210890, 0, 368439633961, 856665505021), (2076049117749, 0, 373702184659, 855595762162),
    (2059908183737, 0, 378990041683, 854527307671), (2044018267561, 0, 384302934703, 853460140311),
    (2028373420344, 0, 389640593388, 852394258866), (2012967878162, 0, 395002747408, 851329662138),
    (1997796054924, 0, 400389126432, 850266348953), (1982852535587, 0, 405799460128, 849204318154),
    (1968132069670, 0, 411233478168, 848143568606), (1953629565063, 0, 416690910219, 847084099190),
    (1939340082118, 0, 422171485952, 846025908808), (1925258827999, 0, 427674935035, 844968996382),
    (1911381151277, 0, 433200987138, 843913360850), (1897702536772, 0, 438749371931, 842859001169),
    (1884218600610, 0, 444319819082, 841805916313), (1870925085496, 0, 449912058262, 840754105275),
    (1857817856194, 0, 455525819139, 839703567063), (1844892895193, 0, 461160831382, 838654300703),
    (1832146298560, 0, 466816824662, 837606305237), (1819574271965, 0, 472493528648, 836559579723),
    (1807173126874, 0, 478190673008, 835514123236), (1794939276896, 0, 483907987413, 834469934865),
    (1782869234286, 0, 489645201531, 833427013715), (1770959606583, 0, 495402045033, 832385358905),
    (1759207093389, 0, 501178247586, 831344969570), (1747608483281, 0, 506973538862, 830305844858),
    (1736160650836, 0, 512787648528, 829267983930), (1724860553788, 0, 518620306255, 828231385964),
    (1713705230285, 0, 524471241712, 827196050147), (1702691796258, 0, 530340184568, 826161975681),
    (1691817442899, 0, 536226864492, 825129161782), (1681079434224, 0, 542131011155, 824097607676),
    (1670475104743, 0, 548052354224, 823067312602), (1660001857204, 0, 553990623370, 822038275810),
    (1649657160442, 0, 559945548263, 821010496562), (1639438547290, 0, 565916858570, 819983974130),
    (1629343612581, 0, 571904283962, 818958707798), (1619370011217, 0, 577907554108, 817934696861),
    (1609515456319, 0, 583926398678, 816911940620), (1599777717430, 0, 589960547340, 815890438391),
    (1590154618801, 0, 596009729765, 814870189495), (1580644037727, 0, 602073675621, 813851193265),
    (1571243902948, 0, 608152114578, 812833449040), (1561952193105, 0, 614244776305, 811816956171),
    (1552766935257, 0, 620351390472, 810801714013), (1543686203441, 0, 626471686747, 809787721932),
    (1534708117294, 0, 632605394801, 808774979300), (1525830840713, 0, 638752244303, 807763485495),
    (1517052580568, 0, 644911964922, 806753239904), (1508371585462, 0, 651084286327, 805744241918),
    (1499786144521, 0, 657268938188, 804736490937), (1491294586244, 0, 663465650173, 803729986363),
    (1482895277377, 0, 669674151954, 802724727607), (1474586621832, 0, 675894173198, 801720714083),
    (1466367059642, 0, 682125443575, 800717945210), (1458235065947, 0, 688367692755, 799716420411),
    (1450189150024, 0, 694620650407, 798716139115), (1442227854335, 0, 700884046200, 797717100752),
    (1434349753618, 0, 707157609804, 796719304756), (1426553454002, 0, 713441070888, 795722750567),
    (1418837592150, 0, 719734159121, 794727437623), (1411200834439, 0, 726036604173, 793733365369),
    (1403641876153, 0, 732348135713, 792740533247), (1396159440709, 0, 738668483411, 791748940706),
    (1388752278913, 0, 744997376935, 790758587191), (1381419168226, 0, 751334545955, 789769472153),
    (1374158912068, 0, 757679720141, 788781595039), (1366970339132, 0, 764032629162, 787794955300),
    (1359852302727, 0, 770393002687, 786809552385), (1352803680138, 0, 776760570386, 785825385743),
    (1345823372007, 0, 783135061927, 784842454821), (1338910301733, 0, 789516206981, 783860759068),
    (1332063414887, 0, 795903735217, 782880297928), (1325281678654, 0, 802297376304, 781901070845),
    (1318564081279, 0, 808696859911, 780923077260), (1311909631542, 0, 815101915708, 779946316614),
    (1305317358241, 0, 821512273364, 778970788340), (1298786309691, 0, 827927662549, 777996491873),
    (1292315553243, 0, 834347812931, 777023426641), (1285904174812, 0, 840772454181, 776051592070),
    (1279551278421, 0, 847201315967, 775080987580), (1273255985759, 0, 853634127959, 774111612587),
    (1267017435748, 0, 860070619827, 773143466502), (1260834784131, 0, 866510521239, 772176548731),
    (1254707203060, 0, 872953561866, 771210858673), (1248633880707, 0, 879399471375, 770246395723),
    (1242614020880, 0, 885847979438, 769283159266), (1236646842652, 0, 892298815722, 768321148683),
    (1230731579998, 0, 898751709898, 767360363348), (1224867481446, 0, 905206391635, 766400802624),
    (1219053809733, 0, 911662590602, 765442465869), (1213289841479, 0, 918120036469, 764485352433),
    (1207574866859, 0, 924578458904, 763529461653), (1201908189292, 0, 931037587578, 762574792863),
    (1196289125138, 0, 937497152160, 761621345382), (1190717003396, 0, 943956882318, 760669118523),
    (1185191165423, 0, 950416507723, 759718111585), (1179710964647, 0, 956875758043, 758768323860),
    (1174275766299, 0, 963334362949, 757819754627), (1168884947144, 0, 969792052109, 756872403153),
    (1163537895225, 0, 976248555193, 755926268695), (1158234009609, 0, 982703601870, 754981350497),
    (1152972700146, 0, 989156921810, 754037647789), (1147753387225, 0, 995608244681, 753095159790),
    (1142575501547, 0, 1002057300154, 752153885704),
    (1137438483897, 0, 1008503817898, 751213824724),
    (1132341784924, 0, 1014947527581, 750274976024),
    (1127284864927, 0, 1021388158874, 749337338769),
    (1122267193646, 0, 1027825441445, 748400912104),
    (1117288250057, 0, 1034259104965, 747465695163),
    (1112347522176, 0, 1040688879102, 746531687060),
    (1107444506866, 0, 1047114493525, 745598886896),
    (1102578709648, 0, 1053535677905, 744667293755),
    (1097749644516, 0, 1059952161911, 743736906703),
    (1092956833760, 0, 1066363675211, 742807724789),
    (1088199807793, 0, 1072769947476, 741879747043),
    (1083478104977, 0, 1079170708374, 740952972480),
    (1078791271461, 0, 1085565687575, 740027400093),
    (1074138861019, 0, 1091954614748, 739103028858),
    (1069520434890, 0, 1098337219563, 738179857730),
    (1064935561625, 0, 1104713231689, 737257885646),
    (1060383816941, 0, 1111082380796, 736337111522),
    (1055864783569, 0, 1117444396552, 735417534252),
    (1051378051114, 0, 1123799008627, 734499152710),
    (1046923215917, 0, 1130145946691, 733581965750),
    (1042499880916, 0, 1136484940413, 732665972200),
    (1038107655516, 0, 1142815719462, 731751170870),
    (1033746155458, 0, 1149138013507, 730837560543),
    (1029415002694, 0, 1155451552219, 729925139984),
    (1025113825262, 0, 1161756065265, 729013907928),
    (1020842257168, 0, 1168051282317, 728103863091),
    (1016599938265, 0, 1174336933042, 727195004163),
    (1012386514140, 0, 1180612747111, 726287329807),
    (1008201636003, 0, 1186878454192, 725380838662),
    (1004044960576, 0, 1193133783956, 724475529343),
    (999916149986, 0, 1199378466071, 723571400436), (995814871660, 0, 1205612230207, 722668450501),
    (991740798225, 0, 1211834806033, 721766678071), (987693607406, 0, 1218045923218, 720866081652),
    (983672981929, 0, 1224245311433, 719966659720), (979678609428, 0, 1230432700345, 719068410725),
    (975710182348, 0, 1236607819626, 718171333085), (971767397856, 0, 1242770398943, 717275425192),
    (967849957754, 0, 1248920167967, 716380685405), (963957568387, 0, 1255056856366, 715487112054),
    (960089940564, 0, 1261180193811, 714594703439), (956246789471, 0, 1267289909970, 713703457826),
    (952427834589, 0, 1273385734512, 712813373453), (948632799619, 0, 1279467397108, 711924448522),
    (944861412399, 0, 1285534627427, 711036681206), (941113404831, 0, 1291587155137, 710150069641),
    (937388512808, 0, 1297624709908, 709264611931), (933686476137, 0, 1303647021410, 708380306148),
    (930007038470, 0, 1309653819313, 707497150326), (926349947237, 0, 1315644833284, 706615142465),
    (922714953573, 0, 1321619792994, 705734280531), (919101812255, 0, 1327578428112, 704854562453),
    (915510281635, 0, 1333520468308, 703975986122), (911940123577, 0, 1339445643250, 703098549393),
    (908391103395, 0, 1345353682608, 702222250085), (904862989788, 0, 1351244316052, 701347085978),
    (901355554788, 0, 1357117273251, 700473054812), (897868573692, 0, 1362972283874, 699600154289),
    (894401825012, 0, 1368809077590, 698728382073), (890955090415, 0, 1374627384070, 697857735785),
    (887528154669, 0, 1380426932982, 696988213009), (884120805590, 0, 1386207453995, 696119811286),
    (880732833987, 0, 1391968676780, 695252528114), (877364033613, 0, 1397710331004, 694386360953),
    (874014201112, 0, 1403432146339, 693521307216), (870683135971, 0, 1409133852453, 692657364277),
    (867370640471, 0, 1414815179015, 691794529464), (864076519640, 0, 1420475855695, 690932800061),
    (860800581204, 0, 1426115612162, 690072173309), (857542635545, 0, 1431734178086, 689212646401),
    (854302495653, 0, 1437331283135, 688354216488), (851079977085, 0, 1442906656980, 687496880671),
    (847874897918, 0, 1448460029290, 686640636008), (844687078712, 0, 1453991129733, 685785479507),
    (841516342464, 0, 1459499687980, 684931408130), (838362514572, 0, 1464985433700, 684078418790),
    (835225422790, 0, 1470448096561, 683226508350), (832104897194, 0, 1475887406234, 682375673625),
    (829000770142, 0, 1481303092388, 681525911380), (825912876235, 0, 1486694884692, 680677218330),
    (822841052284, 0, 1492062512816, 679829591137), (819785137269, 0, 1497405706428, 678983026413),
    (816744972310, 0, 1502724195199, 678137520717), (813720400626, 0, 1508017708797, 677293070557),
    (810711267507, 0, 1513285976893, 676449672386), (807717420275, 0, 1518528729154, 675607322604),
    (804738708257, 0, 1523745695252, 674766017555), (801774982748, 0, 1528936604854, 673925753531),
    (798826096984, 0, 1534101187631, 673086526766), (795891906108, 0, 1539239173251, 672248333439),
    (792972267140, 0, 1544350291385, 671411169672), (790067038949, 0, 1549434271701, 670575031530),
    (787176082223, 0, 1554490843869, 669739915020), (784299259442, 0, 1559519737558, 668905816090),
    (781436434846, 0, 1564520682438, 668072730630), (778587474411, 0, 1569493408178, 667240654470),
    (775752245822, 0, 1574437644447, 666409583380), (772930618444, 0, 1579353120915, 665579513069),
    (770122463298, 0, 1584239567251, 664750439185), (767327653035, 0, 1589096713124, 663922357313),
    (764546061912, 0, 1593924288204, 663095262977), (761777565764, 0, 1598722022160, 662269151637),
    (759022041983, 0, 1603489644661, 661444018688), (756279369496, 0, 1608226885377, 660619859463),
    (753549428735, 0, 1612933473978, 659796669229), (750832101619, 0, 1617609140132, 658974443187),
    (748127271534, 0, 1622253613509, 658153176471), (745434823305, 0, 1626866623778, 657332864150),
    (742754643176, 0, 1631447900609, 656513501225), (740086618791, 0, 1635997173671, 655695082629),
    (737430639174, 0, 1640514172633, 654877603224), (734786594701, 0, 1644998627165, 654061057806),
    (732154377091, 0, 1649450266936, 653245441098), (729533879376, 0, 1653868821616, 652430747756),
    (726924995887, 0, 1658254020873, 651616972361), (724327622235, 0, 1662605594377, 650804109424),
    (721741655288, 0, 1666923271798, 649992153383), (719166993157, 0, 1671206782805, 649181098603),
    (716603535178, 0, 1675455857067, 648370939375), (714051181888, 0, 1679670224254, 647561669916),
    (711509835016, 0, 1683849614035, 646753284366), (708979397460, 0, 1687993756079, 645945776790),
    (706459773271, 0, 1692102380056, 645139141179), (703950867637, 0, 1696175215634, 644333371444),
    (701452586867, 0, 1700211992485, 643528461418), (698964838376, 0, 1704212440276, 642724404856),
    (696487530666, 0, 1708176288677, 641921195436), (694020573312, 0, 1712103267357, 641118826753),
    (691563876948, 0, 1715993105987, 640317292322), (689117353250, 0, 1719845534235, 639516585580),
    (686680914923, 0, 1723660281770, 638716699876), (684254475685, 0, 1727437078262, 637917628483),
    (681837950253, 0, 1731175653381, 637119364586), (679431254329, 0, 1734875736795, 636321901287),
    (677034304589, 0, 1738537058174, 635525231605), (674647018662, 0, 1742159347188, 634729348472),
    (672269315127, 0, 1745742333505, 633934244734), (669901113490, 0, 1749285746796, 633139913151),
    (667542334178, 0, 1752789316729, 632346346394), (665192898523, 0, 1756252772974, 631553537046),
    (662852728749, 0, 1759675845200, 630761477603), (660521747962, 0, 1763058263076, 629970160469),
    (658199880138, 0, 1766399756273, 629179577959), (655887050107, 0, 1769700054459, 628389722295),
    (653583183547, 0, 1772958887303, 627600585609), (651288206969, 0, 1776175984476, 626812159939),
    (649002047705, 0, 1779351075645, 626024437231), (646724633899, 0, 1782483890482, 625237409336),
    (644455894495, 0, 1785574158655, 624451068009), (642195759229, 0, 1788621609833, 623665404911),
    (639944158611, 0, 1791625973686, 622880411607), (637701023924, 0, 1794586979883, 622096079563),
    (635466287206, 0, 1797504358093, 621312400149), (633239881244, 0, 1800377837987, 620529364635),
    (631021739565, 0, 1803207149232, 619746964191), (628811796420, 0, 1805992021500, 618965189888),
    (626609986783, 0, 1808732184458, 618184032697), (624416246333, 0, 1811427367777, 617403483485),
    (622230511453, 0, 1814077301125, 616623533018), (620052719214, 0, 1816681714173, 615844171958),
    (617882807368, 0, 1819240336589, 615065390862), (615720714342, 0, 1821752898042, 614287180184),
    (613566379225, 0, 1824219128203, 613509530271), (611419741762, 0, 1826638756740, 612732431365),
    (609280742345, 0, 1829011513324, 611955873598), (607149322003, 0, 1831337127622, 611179846996),
    (605025422398, 0, 1833615329305, 610404341476), (602908985811, 0, 1835845848042, 609629346844),
    (600799955140, 0, 1838028413502, 608854852797), (598698273886, 0, 1840162755355, 608080848919),
    (596603886153, 0, 1842248603270, 607307324684), (594516736632, 0, 1844285686917, 606534269451),
    (594992526021, 0, 1846273735964, 0), (592886073169, 0, 1848212480081, 0),
    (590785521771, 0, 1850101648938, 0), (588690842416, 0, 1851940972203, 0),
    (586602005773, 0, 1853730179547, 0), (584518982595, 0, 1855469000639, 0),
    (582441743722, 0, 1857157165147, 0), (580370260075, 0, 1858794402742, 0),
    (578304502659, 0, 1860380443092, 0), (576244442565, 0, 1861915015867, 0),
    (574190050968, 0, 1863397850737, 0), (572141299126, 0, 1864828677370, 0),
    (570098158383, 0, 1866207225436, 0), (568060600167, 0, 1867533224605, 0),
    (566028595991, 0, 1868806404546, 0), (564002117454, 0, 1870026494928, 0),
    (561981136239, 0, 1871193225420, 0), (559965624114, 0, 1872306325693, 0),
    (557955552933, 0, 1873365525414, 0), (555950894634, 0, 1874370554255, 0),
    (553951621244, 0, 1875321141883, 0), (551957704871, 0, 1876217017968, 0),
    (549969117711, 0, 1877057912181, 0), (547985832048, 0, 1877843554189, 0),
    (546007820247, 0, 1878573673663, 0), (544035054764, 0, 1879248000271, 0),
    (542067508138, 0, 1879866263684, 0), (540105152995, 0, 1880428193570, 0),
    (538147962048, 0, 1880933519599, 0), (536195908094, 0, 1881381971441, 0),
    (534248964021, 0, 1881773278763, 0), (532307102798, 0, 1882107171237, 0),
    (530370297486, 0, 1882383378532, 0), (528438521228, 0, 1882601630315, 0),
    (526511747257, 0, 1882761656258, 0), (524589948891, 0, 1882863186030, 0),
    (522673099537, 0, 1882889675735, 0), (520761172687, 0, 1882814095008, 0),
    (518854141921, 0, 1882678936786, 0), (516951980905, 0, 1882483930740, 0),
    (515054663394, 0, 1882228806538, 0), (513162163229, 0, 1881913293851, 0),
    (511274454339, 0, 1881537122346, 0), (509391510739, 0, 1881100021694, 0),
    (507513306534, 0, 1880601721565, 0), (505639815913, 0, 1880041951626, 0),
    (503771013155, 0, 1879420441549, 0), (501906872626, 0, 1878736921001, 0),
    (500047368780, 0, 1877991119653, 0), (498192476157, 0, 1877182767174, 0),
    (496342169387, 0, 1876311593233, 0), (494496423185, 0, 1875377327499, 0),
    (492655212356, 0, 1874379699643, 0), (490818511792, 0, 1873318439332, 0),
    (488986296471, 0, 1872193276238, 0), (487158541463, 0, 1871003940028, 0),
    (485335221922, 0, 1869750160372, 0), (483516313091, 0, 1868431666941, 0),
    (481701790301, 0, 1867048189402, 0), (479891628972, 0, 1865599457426, 0),
    (478085804609, 0, 1864085200682, 0), (476284292807, 0, 1862505148838, 0),
    (474487069249, 0, 1860859031566, 0), (472694109706, 0, 1859146578533, 0),
    (470905390035, 0, 1857367519409, 0), (469120886182, 0, 1855521583864, 0),
    (467340574183, 0, 1853608501567, 0), (465564430158, 0, 1851628002188, 0),
    (463792430318, 0, 1849579815395, 0), (462024550961, 0, 1847463670858, 0),
    (460260768471, 0, 1845279298246, 0), (458501059322, 0, 1843026427230, 0),
    (456745400076, 0, 1840704787477, 0), (454993767381, 0, 1838314108658, 0),
    (453246137974, 0, 1835854120442, 0), (451502488680, 0, 1833324552498, 0),
    (449762796410, 0, 1830725134495, 0), (448027038165, 0, 1828055596104, 0),
    (446295191032, 0, 1825315666992, 0), (444567232185, 0, 1822505076831, 0),
    (442843138888, 0, 1819623555288, 0), (441122888491, 0, 1816670832034, 0),
    (439406458431, 0, 1813646636738, 0), (437693826233, 0, 1810550699068, 0),
    (435984969510, 0, 1807382748696, 0), (434279865960, 0, 1804142515289, 0),
    (432578493372, 0, 1800829728517, 0), (430880829619, 0, 1797444118049, 0),
    (429186852663, 0, 1793985413556, 0), (427496540551, 0, 1790453344706, 0),
    (425809871420, 0, 1786847641169, 0), (424126823491, 0, 1783168032613, 0),
    (422447375073, 0, 1779414248709, 0), (420771504563, 0, 1775586019126, 0),
    (419099190443, 0, 1771683073532, 0), (417430411282, 0, 1767705141598, 0),
    (415765145736, 0, 1763651952993, 0), (414103372548, 0, 1759523237386, 0),
    (412445070546, 0, 1755318724447, 0), (410790218645, 0, 1751038143845, 0),
    (409138795846, 0, 1746681225248, 0), (407490781237, 0, 1742247698328, 0),
    (405846153990, 0, 1737737292752, 0), (404204893366, 0, 1733149738191, 0),
    (402566978709, 0, 1728484764313, 0), (400932389449, 0, 1723742100789, 0),
    (399301105104, 0, 1718921477286, 0), (397673105274, 0, 1714022623476, 0),
    (396048369648, 0, 1709045269027, 0), (394426877998, 0, 1703989143608, 0),
    (392808610181, 0, 1698853976889, 0), (391193546140, 0, 1693639498540, 0),
    (389581665902, 0, 1688345438229, 0), (387972949581, 0, 1682971525625, 0),
    (386367377373, 0, 1677517490400, 0), (384764929559, 0, 1671983062220, 0),
    (383165586506, 0, 1666367970757, 0), (381569328664, 0, 1660671945680, 0),
    (379976136568, 0, 1654894716657, 0), (378385990835, 0, 1649036013358, 0),
    (376798872169, 0, 1643095565452, 0), (375214761355, 0, 1637073102610, 0),
    (373633639262, 0, 1630968354499, 0), (372055486844, 0, 1624781050791, 0),
    (370480285138, 0, 1618613211519, 0), (368908015262, 0, 1612865326916, 0),
    (367338658419, 0, 1607038672485, 0), (365772195895, 0, 1601132990963, 0),
    (364208609056, 0, 1595148025090, 0), (362647879355, 0, 1589083517605, 0),
    (361089988323, 0, 1582939211245, 0), (359534917575, 0, 1576714848750, 0),
    (357982648809, 0, 1570410172858, 0), (356433163803, 0, 1564024926308, 0),
    (354886444418, 0, 1557558851838, 0), (353342472596, 0, 1551011692187, 0),
    (351801230359, 0, 1544383190093, 0), (350262699814, 0, 1537673088296, 0),
    (348726863145, 0, 1530965042237, 0), (347193702618, 0, 1524721400147, 0),
    (345663200581, 0, 1518400050377, 0), (344135339460, 0, 1512000748584, 0),
    (342610101763, 0, 1505523250423, 0), (341087470079, 0, 1498967311550, 0),
    (339567427073, 0, 1492332687622, 0), (338049955494, 0, 1485619134295, 0),
    (336535038167, 0, 1478826407226, 0), (335022658000, 0, 1471954262069, 0),
    (333512797976, 0, 1465002454482, 0), (332005441160, 0, 1457970740120, 0),
    (330500570693, 0, 1450858874640, 0), (328998169797, 0, 1443755674050, 0),
    (327498221772, 0, 1437159658946, 0), (326000709993, 0, 1430487649616, 0),
    (324505617917, 0, 1423739414944, 0), (323012929076, 0, 1416914723811, 0),
    (321522627080, 0, 1410013345101, 0), (320034695617, 0, 1403035047695, 0),
    (318549118449, 0, 1395979600476, 0), (317065879420, 0, 1388846772327, 0),
    (315584962445, 0, 1381636332131, 0), (314106351520, 0, 1374348048769, 0),
    (312630030713, 0, 1366981691125, 0), (311155984171, 0, 1359537028080, 0),
    (309684196114, 0, 1352107381914, 0), (308214650841, 0, 1345227129251, 0),
    (306747332722, 0, 1338272972032, 0), (305282226205, 0, 1331244692606, 0),
    (303819315812, 0, 1324142073316, 0), (302358586137, 0, 1316964896510, 0),
    (300900021852, 0, 1309712944532, 0), (299443607701, 0, 1302385999728, 0),
    (297989328502, 0, 1294983844446, 0), (296537169145, 0, 1287506261029, 0),
    (295087114597, 0, 1279953031824, 0), (293639149894, 0, 1272323939178, 0),
    (292193260148, 0, 1264618765435, 0), (290749430540, 0, 1256934647723, 0),
    (289307646327, 0, 1249841126305, 0), (287867892835, 0, 1242676145819, 0),
    (286430155463, 0, 1235439502242, 0), (284994419682, 0, 1228130991547, 0),
    (283560671034, 0, 1220750409710, 0), (282128895131, 0, 1213297552705, 0),
    (280699077656, 0, 1205772216507, 0), (279271204364, 0, 1198174197091, 0),
    (277845261078, 0, 1190503290431, 0), (276421233692, 0, 1182759292503, 0),
    (274999108170, 0, 1174941999282, 0), (273578870544, 0, 1167051206741, 0),
    (272160506917, 0, 1159187149425, 0), (270744003460, 0, 1151953445750, 0),
    (269329346411, 0, 1144651061528, 0), (267916522080, 0, 1137279806459, 0),
    (266505516842, 0, 1129839490240, 0), (265096317139, 0, 1122329922572, 0),
    (263688909485, 0, 1114750913154, 0), (262283280456, 0, 1107102271684, 0),
    (260879416697, 0, 1099383807862, 0), (259477304922, 0, 1091595331387, 0),
    (258076931907, 0, 1083736651958, 0), (256678284498, 0, 1075807579275, 0),
    (255281349604, 0, 1067807923036, 0), (253886114201, 0, 1059840283812, 0),
    (252492565329, 0, 1052540865415, 0), (251100690095, 0, 1045175853057, 0),
    (249710475669, 0, 1037745070189, 0), (248321909286, 0, 1030248340259, 0),
    (246934978245, 0, 1022685486717, 0), (245549669907, 0, 1015056333015, 0),
    (244165971701, 0, 1007360702602, 0), (242783871113, 0, 999598418927, 0),
    (241403355698, 0, 991769305441, 0), (240024413070, 0, 983873185595, 0),
    (238647030906, 0, 975909882837, 0), (237271196945, 0, 967879220618, 0),
    (235896898988, 0, 959885431835, 0), (234524124898, 0, 952595397015, 0),
    (233152862597, 0, 945243135957, 0), (231783100071, 0, 937828485821, 0),
    (230414825364, 0, 930351283768, 0), (229048026580, 0, 922811366958, 0),
    (227682691886, 0, 915208572551, 0), (226318809505, 0, 907542737708, 0),
    (224956367721, 0, 899813699589, 0), (223595354877, 0, 892021295354, 0),
    (222235759374, 0, 884165362163, 0), (220877569673, 0, 876245737176, 0),
    (219520774291, 0, 868262257554, 0), (218165361804, 0, 860320065486, 0),
    (216811320845, 0, 853114386953, 0), (215458640105, 0, 845850102385, 0),
    (214107308330, 0, 838527062548, 0), (212757314324, 0, 831145118205, 0),
    (211408646948, 0, 823704120123, 0), (210061295116, 0, 816203919065, 0),
    (208715247801, 0, 808644365796, 0), (207370494028, 0, 801025311081, 0),
    (206027022879, 0, 793346605686, 0), (204684823491, 0, 785608100374, 0),
    (203343885053, 0, 777809645911, 0), (202004196811, 0, 769951093061, 0),
    (200665748062, 0, 762137792259, 0), (199328528158, 0, 755090562294, 0),
    (197992526504, 0, 747988568832, 0), (196657732556, 0, 740831676077, 0),
    (195324135824, 0, 733619748228, 0), (193991725871, 0, 726352649487, 0),
    (192660492309, 0, 719030244055, 0), (191330424803, 0, 711652396133, 0),
    (190001513069, 0, 704218969922, 0), (188673746874, 0, 696729829624, 0),
    (187347116036, 0, 689184839439, 0), (186021610421, 0, 681583863569, 0),
    (184697219947, 0, 673926766214, 0), (183373934581, 0, 666318439072, 0),
    (182051744337, 0, 659502123754, 0), (180730639282, 0, 652635078441, 0),
    (179410609528, 0, 645717180542, 0), (178091645236, 0, 638748307466, 0),
    (176773736615, 0, 631728336624, 0), (175456873923, 0, 624657145424, 0),
    (174141047463, 0, 617534611276, 0), (172826247585, 0, 610360611588, 0),
    (171512464688, 0, 603135023771, 0), (170199689214, 0, 595857725233, 0),
    (168887911653, 0, 588528593384, 0), (167577122539, 0, 581147505633, 0),
    (166267312454, 0, 573818272851, 0), (164958472021, 0, 567302982850, 0),
    (163650591910, 0, 560741154970, 0), (162343662836, 0, 554132679545, 0),
    (161037675555, 0, 547477446906, 0), (159732620868, 0, 540775347386, 0),
    (158428489621, 0, 534026271318, 0), (157125272700, 0, 527230109035, 0),
    (155822961035, 0, 520386750868, 0), (154521545598, 0, 513496087151, 0),
    (153221017403, 0, 506558008217, 0), (151921367506, 0, 499572404397, 0),
    (150622587002, 0, 492539166025, 0), (149324667030, 0, 485560457149, 0),
    (148027598768, 0, 479413242382, 0), (146731373434, 0, 473223807418, 0),
    (145435982285, 0, 466992055177, 0), (144141416620, 0, 460717888574, 0),
    (142847667776, 0, 454401210528, 0), (141554727127, 0, 448041923956, 0),
    (140262586089, 0, 441639931776, 0), (138971236114, 0, 435195136905, 0),
    (137680668692, 0, 428707442261, 0), (136390875350, 0, 422176750761, 0),
    (135101847654, 0, 415602965323, 0), (133813577206, 0, 408985988864, 0),
    (132526055643, 0, 402425837431, 0), (131239274641, 0, 396710012649, 0),
    (129953225909, 0, 390956377434, 0), (128667901192, 0, 385164846903, 0),
    (127383292273, 0, 379335336169, 0), (126099390967, 0, 373467760345, 0),
    (124816189123, 0, 367562034547, 0), (123533678626, 0, 361618073889, 0),
    (122251851394, 0, 355635793483, 0), (120970699379, 0, 349615108446, 0),
    (119690214564, 0, 343555933890, 0), (118410388968, 0, 337458184930, 0),
    (117131214641, 0, 331321776680, 0), (115852683663, 0, 325244149889, 0),
    (114574788149, 0, 320018657963, 0), (113297520244, 0, 314759823802, 0),
    (112020872123, 0, 309467574284, 0), (110744835995, 0, 304141836283, 0),
    (109469404095, 0, 298782536677, 0), (108194568691, 0, 293389602342, 0),
    (106920322080, 0, 287962960153, 0), (105646656588, 0, 282502536988, 0),
    (104373564571, 0, 277008259722, 0), (103101038413, 0, 271480055232, 0),
    (101829070526, 0, 265917850393, 0), (100557653350, 0, 260321572084, 0),
    (99286779354, 0, 254785739566, 0), (98016441032, 0, 250104558845, 0),
    (96746630908, 0, 245394528973, 0), (95477341530, 0, 240655588111, 0),
    (94208565473, 0, 235887674421, 0), (92940295339, 0, 231090726064, 0),
    (91672523754, 0, 226264681203, 0), (90405243371, 0, 221409477999, 0),
    (89138446866, 0, 216525054614, 0), (87872126942, 0, 211611349209, 0),
    (86606276323, 0, 206668299946, 0), (85340887761, 0, 201695844986, 0),
    (84075954027, 0, 196693922493, 0), (82811467919, 0, 191753871305, 0),
    (81547422257, 0, 187665472979, 0), (80283809881, 0, 183552710293, 0),
    (79020623657, 0, 179415532178, 0), (77757856471, 0, 175253887566, 0),
    (76495501229, 0, 171067725391, 0), (75233550861, 0, 166856994584, 0),
    (73971998317, 0, 162621644077, 0), (72710836565, 0, 158361622803, 0),
    (71450058597, 0, 154076879693, 0), (70189657423, 0, 149767363682, 0),
    (68929626072, 0, 145433023699, 0), (67669957592, 0, 141073808678, 0),
    (66410645051, 0, 136777709489, 0), (65151681536, 0, 133324570392, 0),
    (63893060149, 0, 129851510881, 0), (62634774012, 0, 126358490110, 0),
    (61376816265, 0, 122845467232, 0), (60119180063, 0, 119312401401, 0),
    (58861858581, 0, 115759251772, 0), (57604845006, 0, 112185977499, 0),
    (56348132544, 0, 108592537736, 0), (55091714417, 0, 104978891637, 0),
    (53835583860, 0, 101344998356, 0), (52579734126, 0, 97690817047, 0),
    (51324158480, 0, 94016306864, 0), (50068850203, 0, 90406038139, 0),
    (48813802588, 0, 87624213872, 0), (47559008945, 0, 84826840618, 0),
    (46304462595, 0, 82013887173, 0), (45050156872, 0, 79185322336, 0),
    (43796085124, 0, 76341114904, 0), (42542240709, 0, 73481233674, 0),
    (41288616998, 0, 70605647445, 0), (40035207376, 0, 67714325014, 0),
    (38782005235, 0, 64807235179, 0), (37529003981, 0, 61884346737, 0),
    (36276197030, 0, 58945628486, 0), (35023577807, 0, 55991049223, 0),
    (33771139749, 0, 53101782395, 0), (32518876300, 0, 51020545033, 0),
    (31266780915, 0, 48928027034, 0), (30014847058, 0, 46824206236, 0),
    (28763068201, 0, 44709060476, 0), (27511437824, 0, 42582567592, 0),
    (26259949415, 0, 40444705422, 0), (25008596469, 0, 38295451803, 0),
    (23757372489, 0, 36134784573, 0), (22506270985, 0, 33962681570, 0),
    (21255285473, 0, 31779120632, 0), (20004409475, 0, 29584079595, 0),
    (18753636518, 0, 27377536298, 0), (17502960137, 0, 25237386144, 0),
    (16252373870, 0, 23878930152, 0), (15001871259, 0, 22513329588, 0),
    (13751445854, 0, 21140570705, 0), (12501091206, 0, 19760639756, 0),
    (11250800870, 0, 18373522995, 0), (10000568405, 0, 16979206676, 0),
    (8750387374, 0, 15577677051, 0), (7500251342, 0, 14168920375, 0),
    (6250153874, 0, 12752922902, 0), (5000088542, 0, 11329670883, 0),
    (3750048916, 0, 9899150574, 0), (2500028568, 0, 8461348227, 0), (1250021071, 0, 7091094854, 0)]
  idx := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
    9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11,
    11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13,
    13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15,
    15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17,
    17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
    19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20,
    20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22]
/-- cells for `n ≤ 21` -/
private def cellsP : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
  (1, 1000000000000, 22756, [(10750, 190), (11878, 196), (13303, 200), (14899, 200), (16686,
    200), (18688, 200), (20930, 200), (22756, 200)]),
  (2, 1414213562374, 32181, [(10257, 165), (10472, 166), (10660, 167), (10836, 167), (11005,
    168), (11175, 168), (11349, 169), (11537, 170), (11742, 170), (11978, 171), (12258, 172),
    (12607, 173), (13061, 174), (13684, 176), (14619, 179), (16180, 182), (18121, 187), (20295,
    194), (22730, 200), (25457, 200), (28511, 200), (31932, 200), (32181, 200)]),
  (3, 1732050807569, 39413, [(10206, 154), (10375, 154), (10517, 154), (10641, 154), (10753,
    154), (10853, 154), (10944, 154), (11028, 155), (11107, 155), (11181, 155), (11251, 155),
    (11318, 155), (11383, 155), (11446, 155), (11507, 156), (11567, 156), (11626, 156), (11685,
    156), (11744, 156), (11803, 156), (11863, 156), (11924, 156), (11986, 157), (12050, 157),
    (12116, 157), (12185, 157), (12257, 157), (12333, 157), (12413, 158), (12498, 158), (12589,
    158), (12689, 158), (12799, 159), (12919, 159), (13054, 159), (13206, 160), (13379, 160),
    (13582, 161), (13823, 161), (14113, 162), (14469, 163), (14923, 164), (15524, 165), (16352,
    167), (17578, 169), (19555, 172), (21901, 178), (24529, 185), (27472, 192), (30768, 200),
    (34460, 200), (38595, 200), (39413, 200)]),
  (4, 2000000000000, 45511, [(10210, 146), (10388, 145), (10540, 145), (10675, 145), (10797,
    145), (10910, 145), (11016, 145), (11116, 145), (11209, 146), (11298, 146), (11384, 146),
    (11467, 146), (11548, 146), (11626, 146), (11703, 146), (11779, 146), (11854, 146), (11928,
    147), (12002, 147), (12076, 147), (12150, 147), (12224, 147), (12299, 147), (12375, 147),
    (12453, 148), (12532, 148), (12613, 148), (12696, 148), (12783, 148), (12873, 148), (12967,
    149), (13065, 149), (13169, 149), (13279, 149), (13397, 149), (13522, 150), (13657, 150),
    (13803, 150), (13964, 151), (14142, 151), (14340, 152), (14564, 152), (14818, 153), (15109,
    153), (15455, 154), (15867, 155), (16372, 156), (17015, 157), (17859, 159), (19013, 161),
    (20723, 163), (23209, 167), (25994, 174), (29113, 181), (32606, 189), (36518, 197), (40900,
    200), (45511, 200)]),
  (5, 2236067977500, 50882, [(10234, 140), (10431, 139), (10603, 139), (10762, 139), (10909,
    139), (11048, 139), (11183, 139), (11313, 139), (11441, 139), (11566, 139), (11689, 139),
    (11811, 139), (11934, 139), (12056, 139), (12179, 140), (12306, 140), (12435, 140), (12565,
    140), (12697, 140), (12833, 140), (12974, 141), (13119, 141), (13269, 141), (13427, 141),
    (13592, 142), (13765, 142), (13948, 142), (14139, 143), (14344, 143), (14565, 144), (14803,
    144), (15062, 145), (15350, 145), (15666, 146), (16024, 147), (16436, 148), (16913, 149),
    (17475, 149), (18162, 151), (19012, 152), (20134, 154), (21681, 156), (23996, 159), (26875,
    164), (30100, 171), (33712, 179), (37757, 187), (42287, 196), (47361, 200), (50882, 200)]),
  (6, 2449489742784, 55739, [(10257, 135), (10472, 134), (10668, 134), (10850, 134), (11024,
    133), (11194, 133), (11363, 133), (11530, 133), (11699, 133), (11871, 133), (12046, 134),
    (12226, 134), (12411, 134), (12602, 134), (12799, 134), (13002, 135), (13215, 135), (13434,
    135), (13663, 135), (13905, 136), (14158, 136), (14423, 137), (14706, 137), (15001, 138),
    (15317, 138), (15661, 139), (16033, 140), (16438, 140), (16892, 141), (17398, 142), (17975,
    143), (18648, 144), (19451, 146), (20435, 148), (21680, 149), (23345, 152), (25751, 155),
    (28841, 160), (32301, 167), (36177, 174), (40518, 182), (45380, 191), (50825, 200), (55739,
    200)]),
  (7, 2645751311065, 60205, [(10285, 130), (10525, 130), (10741, 129), (10947, 129), (11149,
    129), (11351, 129), (11552, 129), (11762, 129), (11979, 129), (12203, 129), (12439, 129),
    (12682, 129), (12937, 129), (13209, 130), (13493, 130), (13789, 130), (14104, 131), (14434,
    131), (14785, 132), (15158, 132), (15555, 133), (15976, 134), (16425, 135), (16909, 135),
    (17439, 136), (18027, 137), (18676, 138), (19411, 140), (20265, 141), (21290, 143), (22547,
    145), (24173, 148), (26393, 150), (29560, 154), (33107, 160), (37079, 168), (41528, 176),
    (46511, 185), (52092, 193), (58343, 200), (60205, 200)]),
  (8, 2828427124747, 64361, [(10304, 127), (10564, 126), (10801, 125), (11028, 125), (11254,
    125), (11485, 125), (11721, 125), (11967, 125), (12230, 125), (12509, 125), (12807, 125),
    (13125, 125), (13461, 126), (13819, 126), (14200, 126), (14605, 127), (15036, 127), (15494,
    128), (15979, 129), (16502, 130), (17058, 131), (17657, 132), (18301, 133), (19004, 134),
    (19787, 135), (20658, 137), (21664, 138), (22860, 140), (24337, 142), (26207, 146), (28810,
    149), (32267, 153), (36139, 159), (40475, 167), (45332, 175), (50771, 184), (56863, 193),
    (63686, 200), (64361, 200)]),
  (9, 3000000000000, 68266, [(10327, 124), (10601, 123), (10854, 122), (11102, 122), (11351,
    121), (11611, 121), (11882, 121), (12171, 121), (12478, 121), (12810, 121), (13170, 121),
    (13558, 122), (13976, 122), (14427, 123), (14913, 123), (15429, 124), (15984, 125), (16575,
    126), (17196, 127), (17856, 128), (18575, 129), (19357, 130), (20208, 131), (21154, 133),
    (22204, 135), (23431, 137), (24879, 139), (26697, 141), (29048, 144), (32424, 149), (36314,
    154), (40671, 161), (45551, 169), (51017, 178), (57139, 188), (63995, 197), (68266, 200)]),
  (10, 3162277660169, 71958, [(10346, 121), (10636, 120), (10910, 119), (11175, 119), (11447,
    118), (11730, 118), (12031, 118), (12357, 118), (12709, 118), (13095, 118), (13517, 118),
    (13978, 119), (14481, 119), (15023, 120), (15599, 121), (16226, 121), (16894, 122), (17605,
    123), (18364, 125), (19171, 126), (20051, 127), (21009, 129), (22051, 130), (23228, 132),
    (24577, 134), (26166, 137), (28127, 139), (30658, 142), (34221, 147), (38327, 152), (42926,
    160), (48077, 168), (53846, 176), (60307, 186), (67543, 195), (71958, 200)]),
  (11, 3316624790356, 75470, [(10360, 118), (10665, 117), (10954, 116), (11241, 116), (11535,
    115), (11842, 115), (12174, 115), (12539, 115), (12938, 115), (13374, 115), (13856, 116),
    (14388, 116), (14967, 117), (15598, 117), (16284, 118), (17016, 119), (17796, 120), (18629,
    122), (19518, 123), (20469, 124), (21504, 126), (22632, 128), (23882, 130), (25291, 132),
    (26925, 134), (28893, 137), (31384, 140), (34796, 144), (38971, 149), (43647, 156), (48884,
    164), (54750, 173), (61320, 182), (68678, 190), (75470, 200)]),
  (12, 3464101615138, 78826, [(10375, 116), (10695, 115), (10995, 114), (11297, 113), (11607,
    113), (11938, 113), (12296, 113), (12692, 113), (13131, 113), (13615, 113), (14150, 113),
    (14746, 114), (15395, 114), (16115, 115), (16884, 116), (17722, 117), (18618, 118), (19577,
    120), (20604, 121), (21704, 123), (22883, 125), (24169, 127), (25596, 129), (27227, 131),
    (29140, 134), (31488, 137), (34557, 140), (38703, 146), (43347, 151), (48548, 159), (54373,
    167), (60897, 176), (68204, 187), (76388, 195), (78826, 200)]),
  (13, 3605551275464, 82045, [(10384, 114), (10714, 113), (11029, 112), (11343, 111), (11672,
    111), (12022, 110), (12409, 110), (12832, 110), (13306, 110), (13829, 111), (14411, 111),
    (15059, 112), (15778, 112), (16575, 113), (17444, 114), (18375, 115), (19373, 117), (20443,
    118), (21572, 120), (22785, 122), (24087, 124), (25509, 126), (27086, 128), (28888, 130),
    (31026, 133), (33701, 136), (37239, 140), (41707, 147), (46711, 152), (52316, 160), (58593,
    169), (65624, 178), (73498, 189), (82045, 198)]),
  (14, 3741657386774, 85142, [(10402, 112), (10743, 110), (11065, 110), (11390, 109), (11731,
    109), (12098, 108), (12505, 108), (12955, 108), (13464, 108), (14030, 109), (14660, 109),
    (15374, 110), (16165, 110), (17027, 111), (17968, 112), (18995, 114), (20080, 115), (21246,
    117), (22480, 119), (23806, 121), (25234, 123), (26795, 125), (28527, 127), (30505, 130),
    (32849, 133), (35804, 136), (39764, 140), (44535, 148), (49879, 153), (55864, 161), (62567,
    170), (70075, 180), (78484, 189), (85142, 200)]),
  (15, 3872983346208, 88130, [(10412, 110), (10763, 109), (11095, 108), (11432, 107), (11789,
    107), (12175, 106), (12602, 106), (13074, 106), (13613, 106), (14212, 107), (14890, 107),
    (15657, 108), (16507, 109), (17450, 110), (18480, 111), (19588, 112), (20781, 114), (22046,
    116), (23388, 117), (24812, 120), (26346, 122), (28024, 124), (29888, 127), (32045, 129),
    (34627, 132), (37872, 136), (42274, 140), (47346, 148), (53027, 154), (59390, 162), (66516,
    171), (74497, 181), (83436, 189), (88130, 200)]),
  (16, 4000000000000, 91021, [(10421, 108), (10781, 107), (11124, 106), (11472, 105), (11842,
    105), (12246, 104), (12692, 104), (13190, 104), (13758, 105), (14401, 105), (15130, 105),
    (15951, 106), (16863, 107), (17874, 108), (18979, 109), (20170, 111), (21436, 113), (22782,
    114), (24211, 116), (25730, 118), (27369, 121), (29164, 123), (31158, 126), (33435, 129),
    (36130, 132), (39584, 136), (44334, 140), (49654, 149), (55612, 154), (62285, 163), (69759,
    172), (78130, 182), (87505, 190), (91021, 200)]),
  (17, 4123105625618, 93822, [(10421, 107), (10786, 105), (11134, 104), (11493, 104), (11874,
    103), (12290, 103), (12750, 103), (13263, 103), (13846, 103), (14507, 103), (15268, 104),
    (16126, 104), (17077, 105), (18133, 107), (19288, 108), (20535, 109), (21882, 111), (23317,
    113), (24824, 115), (26429, 117), (28137, 120), (30009, 122), (32062, 125), (34435, 128),
    (37210, 131), (40697, 135), (45503, 139), (50963, 148), (57078, 153), (63927, 162), (71598,
    171), (80189, 181), (89811, 189), (93822, 200)]),
  (18, 4242640687120, 96542, [(10431, 105), (10801, 104), (11160, 103), (11524, 102), (11912,
    102), (12340, 101), (12819, 101), (13359, 101), (13971, 101), (14664, 102), (15460, 102),
    (16358, 103), (17369, 104), (18492, 105), (19721, 107), (21051, 108), (22471, 110), (23987,
    112), (25582, 114), (27283, 116), (29097, 119), (31060, 121), (33214, 124), (35672, 127),
    (38614, 131), (42304, 134), (47300, 139), (52976, 148), (59333, 153), (66452, 162), (74426,
    171), (83357, 181), (93359, 189), (96542, 200)]),
  (19, 4358898943541, 99187, [(10440, 104), (10816, 102), (11180, 101), (11550, 101), (11949,
    100), (12384, 100), (12871, 100), (13425, 99), (14053, 100), (14776, 100), (15592, 100),
    (16527, 102), (17580, 103), (18748, 104), (20029, 105), (21417, 107), (22902, 109), (24468,
    111), (26142, 113), (27906, 115), (29789, 118), (31799, 121), (34033, 123), (36552, 126),
    (39498, 130), (43200, 133), (48222, 138), (54008, 147), (60488, 152), (67746, 160), (75875,
    170), (84980, 180), (95177, 189), (99187, 200)]),
  (20, 4472135955000, 101764, [(10440, 102), (10821, 101), (11190, 100), (11567, 99), (11972,
    99), (12420, 98), (12919, 98), (13487, 98), (14130, 98), (14871, 98), (15721, 99), (16678,
    100), (17755, 101), (18969, 103), (20302, 104), (21748, 106), (23296, 108), (24932, 110),
    (26660, 112), (28484, 114), (30406, 117), (32486, 120), (34769, 122), (37343, 125), (40353,
    129), (44059, 133), (49015, 137), (54896, 143), (61483, 151), (68860, 159), (77123, 168),
    (86377, 178), (96742, 189), (101764, 200)]),
  (21, 4582575694956, 104277, [(10450, 101), (10836, 100), (11211, 99), (11594, 98), (12006, 97),
    (12456, 97), (12969, 97), (13552, 97), (14212, 97), (14970, 97), (15839, 98), (16833, 98),
    (17952, 99), (19196, 100), (20563, 103), (22065, 105), (23656, 107), (25362, 109), (27144,
    111), (29026, 114), (31011, 116), (33132, 119), (35460, 122), (38052, 125), (41047, 128),
    (44740, 132), (49604, 136), (55556, 142), (62222, 149), (69688, 157), (78050, 167), (87416,
    177), (97905, 188), (104277, 197)])]
/-- cells for the large-`n` range: start, end, and list of `(end, k)` -/
private def cellsE : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1000, 2700, [(1025, 96), (1054, 96), (1086, 96), (1122, 96), (1162, 96), (1206, 96), (1254,
    96), (1300, 96), (1359, 96), (1423, 96), (1494, 96), (1571, 96), (1656, 96), (1700, 96),
    (1792, 96), (1891, 96), (1998, 136), (2111, 136), (2200, 136), (2326, 136), (2452, 136),
    (2585, 136), (2700, 136)]),
  (2700, 4626, [(2839, 160), (2978, 160), (3116, 160), (3200, 160), (3335, 192), (3470, 192),
    (3597, 192), (3600, 192), (3722, 192), (3838, 192), (3900, 192), (4003, 192), (4098, 192),
    (4187, 208), (4200, 224), (4279, 208), (4351, 224), (4416, 224), (4474, 224), (4500, 224),
    (4547, 224), (4589, 240), (4626, 240)]),
  (4626, 5986, [(4660, 240), (4693, 240), (4725, 224), (4758, 224), (4792, 224), (4800, 224),
    (4836, 224), (4875, 224), (4917, 224), (4961, 224), (5009, 224), (5063, 224), (5100, 224),
    (5162, 208), (5230, 208), (5306, 208), (5389, 208), (5483, 208), (5500, 208), (5605, 208),
    (5719, 208), (5847, 208), (5986, 208)]),
  (5986, 32275, [(6136, 208), (6298, 208), (6477, 224), (6500, 224), (6695, 224), (6904, 224),
    (7130, 224), (7363, 240), (7624, 240), (7904, 240), (8000, 240), (8328, 240), (8703, 240),
    (9630, 272), (10000, 272), (11065, 272), (12456, 304), (13000, 352), (15559, 352), (18000,
    352), (24103, 304), (32275, 304)])]

end

/-! ### Soundness of the arithmetic -/

section
open Real

private lemma S0_pos : 0 < S0 := by norm_num [S0]
private lemma S0R_pos : (0 : ℝ) < S0 := by exact_mod_cast S0_pos

private lemma div_lt_succ (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have := div_close a hb
  rw [abs_le] at this; linarith [this.1]

private lemma mu_eq (a b : ℕ) : mu a b = a * b / S0 + 1 := rfl

private lemma mu_ub {x y : ℝ} {a b : ℕ} (hy : 0 ≤ y) (h1 : x ≤ a / S0) (h2 : y ≤ b / S0) :
    x * y ≤ (mu a b : ℕ) / S0 := by
  have hS := S0R_pos
  have h3 : x * y ≤ (a / S0) * (b / S0) := mul_le_mul h1 h2 hy (by positivity)
  refine h3.trans ?_
  have h4 := div_lt_succ (a * b) S0_pos
  rw [mu_eq]; push_cast at h4 ⊢
  rw [le_div_iff₀ hS]
  refine le_trans (le_of_eq ?_) h4
  field_simp

private lemma pw_ub : ∀ {f : ℕ} {x : ℝ} {q e : ℕ}, 0 ≤ x → x ≤ q / S0 → e < 2 ^ f → x ^ e ≤
    (pw f q e : ℕ) / S0
  | 0, x, q, e, _, _, he => by
    have : e = 0 := by simpa using he
    subst this; simp [pw, S0R_pos.ne']
  | f + 1, x, q, e, hx, hq, he => by
    unfold pw
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · simp [S0R_pos.ne']
    have h0 : Nat.beq e 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    rw [h0, Bool.cond_false, force_eq]
    have h2 : x ^ 2 ≤ (mu q q : ℕ) / S0 := by rw [sq]; exact mu_ub hx hq hq
    have h3 := pw_ub (f := f) (sq_nonneg x) h2 (e := e / 2) (by rw [pow_succ] at he; omega)
    rw [← pow_mul] at h3
    have hm : Nat.mod e 2 = e % 2 := rfl
    have hd : Nat.div e 2 = e / 2 := rfl
    rw [hm, hd]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [h]
      have h00 : Nat.beq 0 0 = true := rfl
      rw [h00, Bool.cond_true]
      have : 2 * (e / 2) = e := by omega
      rwa [this] at h3
    · rw [h]
      have : Nat.beq 1 0 = false := rfl
      rw [this, Bool.cond_false]
      have h4 := mu_ub (by positivity) hq h3
      have : e = 2 * (e / 2) + 1 := by omega
      calc x ^ e = x * x ^ (2 * (e / 2)) := by rw [← pow_succ']; exact congrArg _ this
        _ ≤ _ := h4

private lemma nw_ub {x : ℝ} {q r : ℕ} (hr : 0 < r) (hq : x ^ 2 ≤ q / S0) :
    x ≤ (nw q r : ℕ) / S0 := by
  have hS := S0R_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have e : nw q r = (q * S0 / r + r) / 2 + 1 := rfl
  have h1 := div_lt_succ (q * S0) hr
  have h2 : ((q * S0 / r + r : ℕ) : ℝ) / 2 + 1 / 2 ≤ (((q * S0 / r + r) / 2 : ℕ) : ℝ) + 1 := by
    have : q * S0 / r + r + 1 ≤ 2 * ((q * S0 / r + r) / 2) + 2 := by omega
    have : ((q * S0 / r + r + 1 : ℕ) : ℝ) ≤ ((2 * ((q * S0 / r + r) / 2) + 2 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this ⊢; linarith
  rw [e, le_div_iff₀ hS]
  push_cast at h1 h2 ⊢
  have h3 : (x * S0) ^ 2 ≤ q * S0 := by
    rw [mul_pow]; rw [le_div_iff₀ hS] at hq; nlinarith
  have h4 : x * S0 ≤ ((q : ℝ) * S0 / r + r) / 2 := by
    have h5 : (q : ℝ) * S0 / r * r = q * S0 := by field_simp
    have h6 : 0 ≤ (q : ℝ) * S0 / r := by positivity
    nlinarith [sq_nonneg ((q : ℝ) * S0 / r - r), sq_nonneg (x * S0), abs_nonneg (x * S0),
      abs_le_of_sq_le_sq' (a := x * S0) (b := ((q : ℝ) * S0 / r + r) / 2)
        (by nlinarith [sq_nonneg ((q : ℝ) * S0 / r - r)]) (by positivity)]
  linarith

private lemma nw_pos (q r : ℕ) : 0 < nw q r := Nat.succ_pos _

private lemma mpow_ub {x : ℝ} {q r e : ℕ} (hx : 0 ≤ x) (hq : x ^ 2 ≤ q / S0) (hr : x ≤ r / S0)
    (he : e < 64) : x ^ e ≤ (mpow e q r : ℕ) / S0 := by
  have h3 := pw_ub (f := 5) (sq_nonneg x) hq (e := e / 2) (by omega)
  rw [← pow_mul] at h3
  have hm : Nat.mod e 2 = e % 2 := rfl
  have hd : Nat.div e 2 = e / 2 := rfl
  unfold mpow; rw [hm, hd]
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · have h00 : Nat.beq 0 0 = true := rfl
    rw [h, h00, Bool.cond_true]
    have : 2 * (e / 2) = e := by omega
    rwa [this] at h3
  · rw [h]
    have : Nat.beq 1 0 = false := rfl
    rw [this, Bool.cond_false]
    have h4 := mu_ub (by positivity) hr h3
    have : e = 2 * (e / 2) + 1 := by omega
    calc x ^ e = x * x ^ (2 * (e / 2)) := by rw [← pow_succ']; exact congrArg _ this
      _ ≤ _ := h4

private lemma ex_ub {y : ℝ} {z : ℕ} (h : (z : ℝ) / S0 ≤ y) : exp (-y) ≤ (ex z : ℕ) / S0 := by
  have hS := S0R_pos
  have h0 : (0 : ℝ) ≤ z / S0 := by positivity
  have h1 : exp (-y) ≤ exp (-((z : ℝ) / S0)) := exp_le_exp.2 (by linarith)
  refine (h1.trans
    (MathlibExt.Analysis.ODE.TimeStepping.ThetaRule.exp_neg_le_quadratic h0)).trans ?_
  have h2 := div_lt_succ (z * z) (b := 2 * S0) (by have := S0_pos; omega)
  have h3 : ((S0 + z * z / (2 * S0) + 1 : ℕ) : ℝ) - z ≤ ((ex z : ℕ) : ℝ) := by
    unfold ex
    have : S0 + z * z / (2 * S0) + 1 ≤ (S0 + z * z / (2 * S0) + 1 - z) + z := by omega
    have : ((S0 + z * z / (2 * S0) + 1 : ℕ) : ℝ) ≤ ((S0 + z * z / (2 * S0) + 1 - z : ℕ) : ℝ) + z :=
        by
      exact_mod_cast this
    linarith
  rw [le_div_iff₀ hS]
  refine le_trans ?_ h3
  push_cast at h2 ⊢
  have e : (1 - (z : ℝ) / S0 + ((z : ℝ) / S0) ^ 2 / 2) * S0 = S0 - z + (z : ℝ) * z / (2 * S0) := by
    field_simp
  rw [e]; linarith

private lemma sq8_ub : ∀ {f : ℕ} {x : ℝ} {y : ℕ}, 0 ≤ x → x ≤ y / S0 → x ^ (2 ^ f) ≤
    (sq8 f y : ℕ) / S0
  | 0, x, y, _, h => by simpa [sq8] using h
  | f + 1, x, y, hx, h => by
    unfold sq8; rw [force_eq]
    have h2 : x ^ 2 ≤ (mu y y : ℕ) / S0 := by rw [sq]; exact mu_ub hx h h
    have := sq8_ub (f := f) (sq_nonneg x) h2
    rwa [← pow_mul, ← pow_succ'] at this

private lemma expU_ub {y : ℝ} {x : ℕ} (h : (x : ℝ) / S0 ≤ y) : exp (-y) ≤ (expU x : ℕ) / S0 := by
  have hS := S0R_pos
  unfold expU
  cases hb : Nat.ble 28000000000000 x with
  | true =>
    rw [Bool.cond_true]
    rw [Nat.ble_eq] at hb
    have h1 : (28 : ℝ) ≤ y := by
      refine le_trans ?_ h
      rw [le_div_iff₀ hS, S0_real]
      have : ((28000000000000 : ℕ) : ℝ) ≤ x := by exact_mod_cast hb
      push_cast at this; linarith
    have h2 : exp (-y) ≤ exp (-28) := exp_le_exp.2 (by linarith)
    refine h2.trans ?_
    rw [S0_real, exp_neg, inv_eq_one_div, Nat.cast_one]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h3 : (2.7182818283 : ℝ) ^ 28 ≤ exp 1 ^ 28 :=
        pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 28
    rw [← exp_nat_mul] at h3
    norm_num at h3 ⊢; linarith
  | false =>
    rw [Bool.cond_false, force_eq, force_eq]
    have h1 : ((x / 256 : ℕ) : ℝ) / S0 ≤ y / 256 := by
      have : ((x / 256 : ℕ) : ℝ) ≤ x / 256 :=
          by simpa using Nat.cast_div_le (α := ℝ) (m := x) (n := 256)
      calc ((x / 256 : ℕ) : ℝ) / S0 ≤ (x / 256) / S0 := by gcongr
        _ = (x / S0) / 256 := by ring
        _ ≤ y / 256 := by gcongr
    have h2 := sq8_ub (f := 8) (exp_pos _).le (ex_ub h1)
    refine le_trans (le_of_eq ?_) h2
    rw [← exp_nat_mul]; congr 1; push_cast; ring

end

/-! ### Soundness of the sweeps -/

section
open Real

private lemma loopA_eq (nx mv : ℕ → Row → ℕ) (P : Par) : ∀ (ws : List Row) (t : St),
    loopA nx mv P ws t.i t.s t.R t.Rl t.g t.gl t.J t.L t.Z0 t.Z2 t.P2 = ws.foldl (step nx mv P) t
  | [], t => rfl
  | w :: ws, t => by
    have h := loopA_eq nx mv P ws (step nx mv P t w)
    simp only [List.foldl_cons]
    rw [← h]
    simp only [loopA, force_eq]
    rfl

section
variable {nx mv : ℕ → Row → ℕ} {P : Par} {ws : List Row} {s0 : ℕ}

/-- state after `i` rows -/
private def stA (nx mv : ℕ → Row → ℕ) (P : Par) (ws : List Row) (s0 i : ℕ) : St :=
  (ws.take i).foldl (step nx mv P) ⟨0, s0, P.qh, P.ql, S0, S0, 0, 0, 0, 0, 0⟩

private def rw' (ws : List Row) (i : ℕ) : Row := ws.getD i (0, 0, 0, 0)

private lemma stA_succ {i : ℕ} (hi : i < ws.length) :
    stA nx mv P ws s0 (i + 1) = step nx mv P (stA nx mv P ws s0 i) (rw' ws i) := by
  unfold stA rw'
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- modulus value used on row `i` -/
private def mA (nx mv : ℕ → Row → ℕ) (P : Par) (ws : List Row) (s0 i : ℕ) : ℕ :=
  mv (stA nx mv P ws s0 (i + 1)).s (rw' ws i)

variable {lh ll CF CG : ℝ}

/-- real meaning of the parameters -/
private structure ParOK (P : Par) (lh ll CF CG : ℝ) : Prop where
  qh : exp (-lh) ≤ P.qh / S0
  ql : exp (-ll) ≤ P.ql / S0
  qh2 : exp (-(2 * lh)) ≤ P.qh2 / S0
  ql2 : exp (-(2 * ll)) ≤ P.ql2 / S0
  hF : CF ≤ P.nF / P.dF
  hG : CG ≤ P.nG / P.dG
  dF : 0 < P.dF
  dG : 0 < P.dG

private structure InvA (lh ll : ℝ) (i : ℕ) (t : St) : Prop where
  hi : t.i = i
  hR : exp (-(lh * (2 * i + 1))) ≤ t.R / S0
  hRl : exp (-(ll * (2 * i + 1))) ≤ t.Rl / S0
  hg : exp (-(lh * i ^ 2)) ≤ t.g / S0
  hgl : exp (-(ll * i ^ 2)) ≤ t.gl / S0

private lemma invA (hP : ParOK P lh ll CF CG) : ∀ i ≤ ws.length, InvA lh ll i
    (stA nx mv P ws s0 i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hS := S0R_pos
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [stA] using hP.qh
    · simpa [stA] using hP.ql
    · simp [stA, hS.ne']
    · simp [stA, hS.ne']
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    rw [stA_succ (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [step, h1]
    · have := mu_ub (exp_pos _).le h2 hP.qh2
      refine le_trans (le_of_eq ?_) this
      rw [← exp_add]; congr 1; push_cast; ring
    · have := mu_ub (exp_pos _).le h3 hP.ql2
      refine le_trans (le_of_eq ?_) this
      rw [← exp_add]; congr 1; push_cast; ring
    · have := mu_ub (exp_pos _).le h4 h2
      refine le_trans (le_of_eq ?_) this
      rw [← exp_add]; congr 1; push_cast; ring
    · have := mu_ub (exp_pos _).le h5 h3
      refine le_trans (le_of_eq ?_) this
      rw [← exp_add]; congr 1; push_cast; ring

private lemma frac_ub {m k n d : ℕ} {C : ℝ} (hd : 0 < d) (hC : C ≤ n / d) :
    (m : ℝ) / S0 * (C * k) ≤ ((m * k * n / d + 1 : ℕ) : ℝ) / S0 := by
  have hS := S0R_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := div_lt_succ (m * k * n) hd
  push_cast at h1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
  refine le_trans ?_ h1
  have : C * k ≤ n / d * k := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
  calc (m : ℝ) * (C * k) ≤ m * (n / d * k) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = _ := by ring

/-- one-row increments, in real terms -/
private lemma stepA (hP : ParOK P lh ll CF CG) {i : ℕ} (hi : i < ws.length) :
    let t := stA nx mv P ws s0 i
    let t' := stA nx mv P ws s0 (i + 1)
    let m : ℝ := (mA nx mv P ws s0 i : ℝ) / S0
    let F : ℝ := m * (CF * ((3 * (i * i + i) + 1 : ℕ) : ℝ))
    let G : ℝ := m * (CG * ((5 * (i * i * (i * i + 2 * (i + 1)) + i) + 1 : ℕ) : ℝ))
    exp (-(lh * (2 * i + 1))) * ((t.J : ℝ) / S0) + F ≤ (t'.J : ℝ) / S0 ∧
    exp (-(lh * (2 * i + 1))) * ((t.L : ℝ) / S0) + G ≤ (t'.L : ℝ) / S0 ∧
    (t.Z0 : ℝ) / S0 + ((rw' ws i).1 : ℝ) / S0 * ((t.J : ℝ) / S0 + F) ≤ (t'.Z0 : ℝ) / S0 ∧
    (t.Z2 : ℝ) / S0 + ((rw' ws i).1 : ℝ) / S0 * ((t.L : ℝ) / S0 + G) ≤ (t'.Z2 : ℝ) / S0 ∧
    (t.P2 : ℝ) / S0 + ((rw' ws i).2.2.2 : ℝ) / S0 *
      (exp (-(ll * i ^ 2)) + exp (-(ll * (i + 1) ^ 2))) ≤ (t'.P2 : ℝ) / S0 := by
  intro t t' m F G
  have hS := S0R_pos
  obtain ⟨h1, h2, h3, h4, h5⟩ := invA (nx := nx) (mv := mv) (ws := ws) (s0 := s0) hP i (by omega)
  obtain ⟨_, _, _, _, g5⟩ := invA (nx := nx) (mv := mv) (ws := ws) (s0 := s0) hP (i + 1) (by omega)
  have ht' : t' = step nx mv P t (rw' ws i) := stA_succ hi
  have hm : m = ((mv t'.s (rw' ws i) : ℕ) : ℝ) / S0 := rfl
  have hti : t.i = i := h1
  have hFu := frac_ub (m := mv t'.s (rw' ws i)) (k := 3 * (i * i + i) + 1) hP.dF hP.hF
  have hGu := frac_ub (m := mv t'.s (rw' ws i)) (k := 5 * (i * i * (i * i + 2 * (i + 1)) + i) + 1)
    hP.dG hP.hG
  have hs : t'.s = nx t.s (rw' ws i) := by rw [ht']; rfl
  set Fn := mv t'.s (rw' ws i) * (3 * (i * i + i) + 1) * P.nF / P.dF + 1 with hFn
  set Gn := mv t'.s (rw' ws i) * (5 * (i * i * (i * i + 2 * (i + 1)) + i) + 1) * P.nG / P.dG +
      1 with hGn
  have eJ : t'.J = mu t.J t.R + Fn := by rw [ht', hFn, hs]; simp only [step, hti]
  have eL : t'.L = mu t.L t.R + Gn := by rw [ht', hGn, hs]; simp only [step, hti]
  have eZ0 : t'.Z0 = t.Z0 + mu (rw' ws i).1 (t.J + Fn) :=
      by rw [ht', hFn, hs]; simp only [step, hti]
  have eZ2 : t'.Z2 = t.Z2 + mu (rw' ws i).1 (t.L + Gn) :=
      by rw [ht', hGn, hs]; simp only [step, hti]
  have eP2 : t'.P2 = t.P2 + mu (rw' ws i).2.2.2 (t.gl + t'.gl) := by rw [ht']; rfl
  have hFr : F ≤ (Fn : ℝ) / S0 := hFu
  have hGr : G ≤ (Gn : ℝ) / S0 := hGu
  have hJp : (0 : ℝ) ≤ (t.J : ℝ) / S0 := by positivity
  have hLp : (0 : ℝ) ≤ (t.L : ℝ) / S0 := by positivity
  have hFn0 : (0 : ℝ) ≤ (Fn : ℝ) / S0 := by positivity
  have hGn0 : (0 : ℝ) ≤ (Gn : ℝ) / S0 := by positivity
  have hK0 : (0 : ℝ) ≤ ((rw' ws i).1 : ℝ) / S0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eJ]; push_cast; rw [add_div]
    have := mu_ub (x := (t.J : ℝ) / S0) (exp_pos _).le le_rfl h2
    rw [mul_comm] at this; linarith
  · rw [eL]; push_cast; rw [add_div]
    have := mu_ub (x := (t.L : ℝ) / S0) (exp_pos _).le le_rfl h2
    rw [mul_comm] at this; linarith
  · rw [eZ0]; push_cast; rw [add_div]
    have := mu_ub (x := ((rw' ws i).1 : ℝ) / S0) (y := (t.J : ℝ) / S0 + (Fn : ℝ) / S0)
      (a := (rw' ws i).1) (b := t.J + Fn) (by positivity) le_rfl (by push_cast; rw [add_div])
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((t.J : ℝ) / S0)) hFr) hK0
    linarith
  · rw [eZ2]; push_cast; rw [add_div]
    have := mu_ub (x := ((rw' ws i).1 : ℝ) / S0) (y := (t.L : ℝ) / S0 + (Gn : ℝ) / S0)
      (a := (rw' ws i).1) (b := t.L + Gn) (by positivity) le_rfl (by push_cast; rw [add_div])
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((t.L : ℝ) / S0)) hGr) hK0
    linarith
  · rw [eP2]; push_cast; rw [add_div]
    push_cast at g5
    have := mu_ub (x := ((rw' ws i).2.2.2 : ℝ) / S0)
      (y := exp (-(ll * i ^ 2)) + exp (-(ll * (i + 1) ^ 2)))
      (a := (rw' ws i).2.2.2) (b := t.gl + t'.gl) (by positivity) le_rfl
      (by push_cast; rw [add_div]; exact add_le_add h5 g5)
    linarith

/-- the second sweep bounds a sum -/
private lemma loopB_ub {qv : ℕ → Row → ℕ} : ∀ {ws : List Row} {s A : ℕ} {q : ℕ → ℝ}
    (st : ℕ → ℕ), st 0 = s → (∀ i < ws.length, st (i + 1) = nx (st i) (rw' ws i)) →
    (∀ i < ws.length, 0 ≤ q i ∧ q i ≤ (qv (st (i + 1)) (rw' ws i) : ℕ) / S0) →
    (A : ℝ) / S0 + ∑ i ∈ Finset.range ws.length, ((rw' ws i).1 : ℝ) / S0 * q i ≤
      (loopB nx qv ws s A : ℕ) / S0
  | [], s, A, q, st, _, _, _ => by simp [loopB]
  | w :: ws, s, A, q, st, h0, h1, h2 => by
    have e : loopB nx qv (w :: ws) s A = loopB nx qv ws (nx s w) (A + mu w.1 (qv (nx s w) w)) := by
      simp only [loopB, force_eq]; rfl
    have h10 := h1 0 (by simp)
    have hw0 : rw' (w :: ws) 0 = w := rfl
    have hws : ∀ i, rw' (w :: ws) (i + 1) = rw' ws i := fun i => rfl
    rw [hw0, h0] at h10
    have ih := loopB_ub (qv := qv) (ws := ws) (s := nx s w) (A := A + mu w.1 (qv (nx s w) w))
      (q := fun i => q (i + 1)) (fun i => st (i + 1)) h10
      (fun i hi => by have := h1 (i + 1) (by simpa using hi); rwa [hws] at this)
      (fun i hi => by have := h2 (i + 1) (by simpa using hi); rwa [hws] at this)
    rw [e, List.length_cons, Finset.sum_range_succ']
    refine le_trans ?_ ih
    obtain ⟨q0, q1⟩ := h2 0 (by simp)
    rw [zero_add, h10, hw0] at q1
    have := mu_ub (x := (w.1 : ℝ) / S0) q0 le_rfl q1
    simp only [hws, hw0]
    push_cast; rw [add_div]
    linarith
end

end

/-! ### Checks of the rows -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

private def kChk (N i K : ℕ) : Bool :=
  bif Nat.beq i 0 then Nat.ble (1000000 * (103 * N * S0)) (3141592 * (100 * K)) else
  force ((N - i) * S0 / N + 1) fun d =>
  bif Nat.ble (2 * i) N then
    force (1000000 * (3141592 * i) / N) fun y => force (y * y / S0) fun y2 =>
        force (y2 * y / S0) fun y3 =>
    force (y3 * y2 / S0) fun y5 => force (y / 3 + y3 / 45 + 2 * y5 / 945) fun br =>
    force (1000000 * (S0 * N) / (3141592 * i) + 1 - br * (N - i) / N) fun c =>
    Nat.ble (c * c + d * d) (K * K)
  else
    force (1000000 * (3141593 * (N - i)) / N + 1) fun y => force (mu (mu y y) y) fun y3 =>
    force ((y / 3 + 1 + (y3 / 30 + 1)) * (N - i) / N + 1) fun c => Nat.ble (c * c + d * d) (K * K)

private def pChk (N i p : ℕ) : Bool :=
  bif Nat.ble (2 * i) N then
    force (1000000 * (3141593 * i) / N + 1) fun y => force (mu (mu y y) y) fun y3 =>
    force (y / 3 + 1 + (y3 / 30 + 1)) fun q => Nat.ble ((S0 + (mu q q / 2 + 1)) * (N - i) / N + 1) p
  else true

private def vChk (N i j c V : ℕ) : Bool :=
  Nat.ble (j + 1) duals.length && (let d := duals.getD j ⟨0, 0, 0⟩
    Nat.beq d.c c && Nat.ble (V * (20 * N) ^ 3 + d.b * (123 * i) ^ 3) (d.a * (123 * i) ^ 2 *
        (20 * N)) &&
    Nat.ble (V * (20 * N) ^ 3 + d.b * (123 * (i + 1)) ^ 3) (d.a * (123 * (i + 1)) ^ 2 *
        (20 * N)))

private def rowChk (N i j : ℕ) (w : Row) : Bool :=
  kChk N i w.1 && pChk N i w.2.2.2 && vChk N i j w.2.1 w.2.2.1

private def rowsChk (N : ℕ) : ℕ → List Row → List ℕ → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | i, w :: ws, j :: js => rowChk N i j w && force (i + 1) fun i' => rowsChk N i' ws js

private lemma floor_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le

private lemma kChk_zero {N K : ℕ} (h : kChk N 0 K = true) : 103 / 100 * N / π ≤ (K : ℝ) / S0 := by
  have hS := S0R_pos
  have h1 : Nat.ble (1000000 * (103 * N * S0)) (3141592 * (100 * K)) = true := by
    unfold kChk at h
    have h0 : Nat.beq 0 0 = true := rfl
    rwa [h0, Bool.cond_true] at h
  have h2 : 1000000 * (103 * N * S0) ≤ 3141592 * (100 * K) := Nat.le_of_ble_eq_true h1
  have h3 : ((1000000 * (103 * N * S0) : ℕ) : ℝ) ≤ ((3141592 * (100 * K) : ℕ) : ℝ) :=
      Nat.cast_le.2 h2
  clear h h1 h2
  push_cast at h3
  have hp : (3141592 : ℝ) / 1000000 ≤ π := by have := pi_gt_d6; linarith
  have h4 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) K)
  rw [div_le_div_iff₀ pi_pos hS]
  linarith

private lemma k1_le_of_sq {t c d K : ℝ} (hc : cK t ≤ c) (hc0 : 0 ≤ cK t) (ht : 1 - t ≤ d)
    (ht0 : 0 ≤ 1 - t)
    (hK : 0 ≤ K) (h : c * c + d * d ≤ K * K) : k1 t ≤ K := by
  unfold k1
  rw [Real.sqrt_le_left hK]
  nlinarith

private lemma unimodal {a b th0 th th1 V : ℝ} (hb : 0 ≤ b) (h0 : 0 ≤ th0) (h1 : th0 ≤ th)
    (h2 : th ≤ th1) (v0 : V ≤ a * th0 ^ 2 - b * th0 ^ 3) (v1 : V ≤ a * th1 ^ 2 - b * th1 ^ 3) :
    V ≤ a * th ^ 2 - b * th ^ 3 := by
  rcases le_or_gt 0 (a * (th + th0) - b * (th ^ 2 + th * th0 + th0 ^ 2)) with h | h
  · have := mul_nonneg (sub_nonneg.2 h1) h
    nlinarith
  · have hth : 0 ≤ th := h0.trans h1
    have hth1 : 0 ≤ th1 := hth.trans h2
    have h3 : 0 ≤ b * (th ^ 2 + th * th1 + th1 ^ 2) - a * (th + th1) := by
      rcases eq_or_lt_of_le (add_nonneg hth h0) with he | hp
      · have : th = 0 := by linarith
        have : th0 = 0 := by linarith
        subst_vars; simp at h
      · have k1 : (a * (th + th0)) * (th + th1) ≤ (b * (th ^ 2 + th * th0 + th0 ^ 2)) *
            (th + th1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have k2 : 0 ≤ b * ((th1 - th0) * (th * (th1 + th0) + th0 * th1)) :=
          mul_nonneg hb (mul_nonneg (by linarith) (by positivity))
        have k3 : 0 ≤ (b * (th ^ 2 + th * th1 + th1 ^ 2) - a * (th + th1)) * (th + th0) :=
            by nlinarith
        exact nonneg_of_mul_nonneg_left k3 hp
    have := mul_nonneg (sub_nonneg.2 h2) h3
    nlinarith

end

/-! ### Kernel bounds on the left half -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

private lemma kChk_left {N i K : ℕ} (hi : 0 < i) (hiN : i < N) (hb : Nat.ble (2 * i) N = true)
    (h : kChk N i K = true) :
    k1 (i / N) ≤ (K : ℝ) / S0 := by
  have hS := S0R_pos
  have hSe : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  set t : ℝ := (i : ℝ) / N with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one hN']; exact_mod_cast hiN
  have h0 : Nat.beq i 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  unfold kChk at h
  rw [h0, Bool.cond_false, force_eq] at h
  have hsub : ((N - i : ℕ) : ℝ) = N * (1 - t) := by
    rw [Nat.cast_sub hiN.le, ht]; field_simp
  have hd : 1 - t ≤ ((((N - i) * S0 / N + 1 : ℕ)) : ℝ) / S0 := by
    have := div_lt_succ ((N - i) * S0) hN
    rw [le_div_iff₀ hS]; push_cast at this ⊢; rw [hsub] at this
    refine le_trans (le_of_eq ?_) this; field_simp
  generalize (N - i) * S0 / N + 1 = d at h hd
  have hc0 := cK_nonneg ht0 ht1
  have fin : ∀ c : ℕ, cK t ≤ (c : ℝ) / S0 → c * c + d * d ≤ K * K → k1 t ≤ (K : ℝ) / S0 := by
    intro c hc hle
    refine k1_le_of_sq hc hc0 hd (by linarith) (by positivity) ?_
    have hle' : ((c * c + d * d : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    have := div_le_div_of_nonneg_right hle' (by positivity : (0 : ℝ) ≤ S0 * S0)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> field_simp
  rw [hb, Bool.cond_true] at h
  simp only [force_eq] at h
  have h := Nat.le_of_ble_eq_true h
  rw [Nat.ble_eq] at hb
  have ht2 : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ hN']; have : ((2 * i : ℕ) : ℝ) ≤ N := by exact_mod_cast hb
    push_cast at this; linarith
  refine fin _ ((cK_upper_left ht0 ht2).trans ?_) h
  have hp : (3141592 : ℝ) / 1000000 ≤ π := by have := pi_gt_d6; linarith
  have hy : ((1000000 * (3141592 * i) / N : ℕ) : ℝ) / S0 ≤ π * t := by
    rw [div_le_iff₀ hS]
    refine (floor_le _ _).trans ?_
    push_cast; rw [hSe]
    calc (1000000 * (3141592 * i) / N : ℝ) = 3141592 / 1000000 * t * 10 ^ 12 := by rw [ht]; ring
      _ ≤ _ := by gcongr
  set y := 1000000 * (3141592 * i) / N
  have hy0 : (0 : ℝ) ≤ (y : ℝ) / S0 := by positivity
  have mfl : ∀ {a b : ℕ} {u v : ℝ}, (a : ℝ) / S0 ≤ u → (b : ℝ) / S0 ≤ v → 0 ≤ v →
      ((a * b / S0 : ℕ) : ℝ) / S0 ≤ u * v := by
    intro a b u v h1 h2 hv
    have h3 : ((a * b / S0 : ℕ) : ℝ) / S0 ≤ (a / S0) * (b / S0) := by
      rw [div_le_iff₀ hS]; refine (floor_le _ _).trans (le_of_eq ?_); push_cast; field_simp
    exact h3.trans (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1))
  have hpt : 0 ≤ π * t := by positivity
  have hy2 := mfl hy hy hpt
  set y2 := y * y / S0
  have hy3 := mfl hy2 hy hpt
  set y3 := y2 * y / S0
  have hy5 := mfl hy3 hy2 (by positivity)
  set y5 := y3 * y2 / S0
  have hbr : ((y / 3 + y3 / 45 + 2 * y5 / 945 : ℕ) : ℝ) / S0 ≤
      π * t / 3 + (π * t) ^ 3 / 45 + 2 * (π * t) ^ 5 / 945 := by
    have b1 := floor_le y 3
    have b2 := floor_le y3 45
    have b3 := floor_le (2 * y5) 945
    push_cast at b1 b2 b3 ⊢
    rw [div_le_iff₀ hS] at hy hy3 hy5 ⊢
    nlinarith
  set br := y / 3 + y3 / 45 + 2 * y5 / 945
  have hbr2 : ((br * (N - i) / N : ℕ) : ℝ) / S0 ≤
      (1 - t) * (π * t / 3 + (π * t) ^ 3 / 45 + 2 * (π * t) ^ 5 / 945) := by
    have h1 : ((br * (N - i) / N : ℕ) : ℝ) ≤ br * (1 - t) := by
      refine (floor_le _ _).trans (le_of_eq ?_); push_cast; rw [hsub]; field_simp
    have h2 := mul_le_mul_of_nonneg_right hbr (by linarith : 0 ≤ 1 - t)
    calc ((br * (N - i) / N : ℕ) : ℝ) / S0 ≤ br * (1 - t) / S0 := by gcongr
      _ = br / S0 * (1 - t) := by ring
      _ ≤ _ := by linarith
  have hpos : 1 / (π * t) ≤ ((1000000 * (S0 * N) / (3141592 * i) + 1 : ℕ) : ℝ) / S0 := by
    have h1 := div_lt_succ (1000000 * (S0 * N)) (b := 3141592 * i) (by positivity)
    push_cast at h1 ⊢
    rw [le_div_iff₀ hS]; refine le_trans ?_ h1
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (N : ℝ) * t = i := by rw [ht]; field_simp
    have h3 : (3141592 : ℝ) ≤ 1000000 * π := by linarith
    calc (S0 : ℝ) * (3141592 * i) ≤ S0 * (1000000 * π * i) := by gcongr
      _ = _ := by rw [← e]; ring
  have hfin := sub_cast_ge (1000000 * (S0 * N) / (3141592 * i) + 1) (br * (N - i) / N)
  have := div_le_div_of_nonneg_right hfin hS.le
  rw [sub_div] at this
  linarith

end

/-! ### Kernel bounds on the right half -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

private lemma kChk_right {N i K : ℕ} (hi : 0 < i) (hiN : i < N) (hb : Nat.ble (2 * i) N = false)
    (h : kChk N i K = true) :
    k1 (i / N) ≤ (K : ℝ) / S0 := by
  have hS := S0R_pos
  have hSe : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  set t : ℝ := (i : ℝ) / N with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one hN']; exact_mod_cast hiN
  have h0 : Nat.beq i 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  unfold kChk at h
  rw [h0, Bool.cond_false, force_eq] at h
  have hsub : ((N - i : ℕ) : ℝ) = N * (1 - t) := by
    rw [Nat.cast_sub hiN.le, ht]; field_simp
  have hd : 1 - t ≤ ((((N - i) * S0 / N + 1 : ℕ)) : ℝ) / S0 := by
    have := div_lt_succ ((N - i) * S0) hN
    rw [le_div_iff₀ hS]; push_cast at this ⊢; rw [hsub] at this
    refine le_trans (le_of_eq ?_) this; field_simp
  generalize (N - i) * S0 / N + 1 = d at h hd
  have hc0 := cK_nonneg ht0 ht1
  have fin : ∀ c : ℕ, cK t ≤ (c : ℝ) / S0 → c * c + d * d ≤ K * K → k1 t ≤ (K : ℝ) / S0 := by
    intro c hc hle
    refine k1_le_of_sq hc hc0 hd (by linarith) (by positivity) ?_
    have hle' : ((c * c + d * d : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    have := div_le_div_of_nonneg_right hle' (by positivity : (0 : ℝ) ≤ S0 * S0)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> field_simp
  rw [hb, Bool.cond_false] at h
  simp only [force_eq] at h
  have h := Nat.le_of_ble_eq_true h
  have hb' : ¬ (2 * i ≤ N) := by rw [← Nat.ble_eq, hb]; simp
  have ht2 : 1 / 2 ≤ t := by
    rw [ht, le_div_iff₀ hN']; have : (N : ℝ) ≤ ((2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at this; linarith
  refine fin _ ((cK_upper_right ht2 ht1).trans ?_) h
  have hp : π ≤ (3141593 : ℝ) / 1000000 := by have := pi_lt_d6; linarith
  have hu0 : 0 ≤ 1 - t := by linarith
  have hy : π * (1 - t) ≤ ((1000000 * (3141593 * (N - i)) / N + 1 : ℕ) : ℝ) / S0 := by
    have h1 := div_lt_succ (1000000 * (3141593 * (N - i))) hN
    rw [le_div_iff₀ hS]; push_cast at h1 ⊢; refine le_trans ?_ h1
    rw [hsub, hSe]
    calc π * (1 - t) * 10 ^ 12 ≤ 3141593 / 1000000 * (1 - t) * 10 ^ 12 := by gcongr
      _ = _ := by field_simp; norm_num
  set y := 1000000 * (3141593 * (N - i)) / N + 1
  have hpt : 0 ≤ π * (1 - t) := by positivity
  have hy2 := mu_ub hpt hy hy
  have hy3 := mu_ub hpt hy2 hy
  set y3 := mu (mu y y) y
  have b1 := div_lt_succ y (b := 3) (by norm_num)
  have b2 := div_lt_succ y3 (b := 30) (by norm_num)
  have hbr : π * (1 - t) / 3 + (π * (1 - t)) ^ 3 / 30 ≤
      ((y / 3 + 1 + (y3 / 30 + 1) : ℕ) : ℝ) / S0 := by
    push_cast at b1 b2 ⊢
    rw [le_div_iff₀ hS] at hy hy3 ⊢
    nlinarith
  set br := y / 3 + 1 + (y3 / 30 + 1)
  have h1 := div_lt_succ (br * (N - i)) hN
  rw [le_div_iff₀ hS]; push_cast at h1 ⊢; refine le_trans ?_ h1
  rw [hsub]
  rw [le_div_iff₀ hS] at hbr
  have := mul_le_mul_of_nonneg_left hbr hu0
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> field_simp

end

/-! ### Gaussian weights -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

private lemma pChk_sound {N i p : ℕ} (hN : 0 < N) (hi : 2 * i ≤ N) (h : pChk N i p = true) :
    pU (i / N) ≤ (p : ℝ) / S0 := by
  have hS := S0R_pos
  have hSe : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set t : ℝ := (i : ℝ) / N with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ hN']; have : ((2 * i : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
    push_cast at this; linarith
  have hsub : ((N - i : ℕ) : ℝ) = N * (1 - t) := by
    rw [Nat.cast_sub (by omega), ht]; field_simp
  have hb : Nat.ble (2 * i) N = true := by rwa [Nat.ble_eq]
  unfold pChk at h
  rw [hb, Bool.cond_true] at h
  simp only [force_eq] at h
  have h := Nat.le_of_ble_eq_true h
  have hy : 3141593 / 1000000 * t ≤ ((1000000 * (3141593 * i) / N + 1 : ℕ) : ℝ) / S0 := by
    have h1 := div_lt_succ (1000000 * (3141593 * i)) hN
    rw [le_div_iff₀ hS]; push_cast at h1 ⊢; refine le_trans (le_of_eq ?_) h1
    rw [hSe, ht]; ring
  set y := 1000000 * (3141593 * i) / N + 1
  have hpt : 0 ≤ 3141593 / 1000000 * t := by positivity
  have hy3 := mu_ub hpt (mu_ub hpt hy hy) hy
  set y3 := mu (mu y y) y
  have b1 := div_lt_succ y (b := 3) (by norm_num)
  have b2 := div_lt_succ y3 (b := 30) (by norm_num)
  have hq : 3141593 / 1000000 * t / 3 + (3141593 / 1000000 * t) ^ 3 / 30 ≤
      ((y / 3 + 1 + (y3 / 30 + 1) : ℕ) : ℝ) / S0 := by
    push_cast at b1 b2 ⊢
    rw [le_div_iff₀ hS] at hy hy3 ⊢
    nlinarith
  set q := y / 3 + 1 + (y3 / 30 + 1)
  set Q := 3141593 / 1000000 * t / 3 + (3141593 / 1000000 * t) ^ 3 / 30 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hqq := mu_ub hQ0 hq hq
  have b3 := div_lt_succ (mu q q) (b := 2) (by norm_num)
  have hv : 1 + Q ^ 2 / 2 ≤ ((S0 + (mu q q / 2 + 1) : ℕ) : ℝ) / S0 := by
    push_cast at b3 ⊢
    rw [le_div_iff₀ hS] at hqq ⊢
    nlinarith
  set v := S0 + (mu q q / 2 + 1)
  have h1 := div_lt_succ (v * (N - i)) hN
  have h2 : ((v * (N - i) / N + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h
  unfold pU
  rw [← hQ, le_div_iff₀ hS]
  push_cast at h1 h2
  refine le_trans ?_ (h1.trans h2)
  rw [hsub]
  rw [le_div_iff₀ hS] at hv
  have := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1 - t)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> field_simp

end

/-! ### Verified tables -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

/-- mathematical content of a verified table of rows -/
private structure RowsOK (N : ℕ) (ws : List Row) : Prop where
  len : ws.length = N
  K0 : 103 / 100 * N / π ≤ ((rw' ws 0).1 : ℝ) / S0
  K : ∀ i, 0 < i → i < N → k1 (i / N) ≤ ((rw' ws i).1 : ℝ) / S0
  p : ∀ i, i < N → 2 * i ≤ N → pU (i / N) ≤ ((rw' ws i).2.2.2 : ℝ) / S0
  m : ∀ i, i < N → ∀ μ : Measure ℝ, IsStandardizedLaw μ → ∀ t, (i : ℝ) / N ≤ t →
      t ≤ (i + 1 : ℝ) / N →
    ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ 2 ≤
      1 + ((rw' ws i).2.1 : ℝ) / S0 - 2 / (thirdMoment μ + 1) ^ 2 * (((rw' ws i).2.2.1 : ℝ) / S0)

private lemma rowsChk_get {N : ℕ} : ∀ {ws : List Row} {js : List ℕ}
    {i0 : ℕ}, rowsChk N i0 ws js = true →
    ∀ i < ws.length, ∃ j, rowChk N (i0 + i) j (rw' ws i) = true
  | [], _, _, _, i, hi => by simp at hi
  | w :: ws, [], _, h, _, _ => by simp [rowsChk] at h
  | w :: ws, j :: js, i0, h, i, hi => by
    unfold rowsChk at h
    rw [force_eq, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨j, h.1⟩
    | succ i =>
      obtain ⟨j', hj'⟩ := rowsChk_get h.2 i (by simpa using hi)
      refine ⟨j', ?_⟩
      have e : i0 + (i + 1) = i0 + 1 + i := by omega
      rw [e]; exact hj'

private lemma vChk_sound (hk : trigLoop dualChk 896 0 (2 * S0) S0 0 = true) {N i j c V : ℕ}
    (hN : 0 < N)
    (h : vChk N i j c V = true) {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) {t : ℝ}
    (h1 : (i : ℝ) / N ≤ t) (h2 : t ≤ (i + 1 : ℝ) / N) :
    ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ 2 ≤
      1 + (c : ℝ) / S0 - 2 / (thirdMoment μ + 1) ^ 2 * ((V : ℝ) / S0) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : 0 ≤ t := le_trans (by positivity) h1
  unfold vChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hj, h⟩ := h
  have hj := Nat.le_of_ble_eq_true hj
  have hmem : duals.getD j ⟨0, 0, 0⟩ ∈ duals := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  revert h hmem
  generalize duals.getD j ⟨0, 0, 0⟩ = d
  obtain ⟨c', a, b⟩ := d
  intro h hmem
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hc, hv0⟩, hv1⟩ := h
  have hc : c' = c := Nat.eq_of_beq_eq_true hc
  have hv0 := Nat.le_of_ble_eq_true hv0
  have hv1 := Nat.le_of_ble_eq_true hv1
  subst hc
  have hval := fun y (hy : 0 ≤ y) => dual_valid hk hmem hy
  clear hk hmem
  have hS : (S0 : ℝ) = 10 ^ 12 := S0_real
  set a' : ℝ := (a : ℝ) / 10 ^ 12 with ha'
  set b' : ℝ := (b : ℝ) / 10 ^ 12 with hb'
  have ha0 : 0 ≤ a' := by positivity
  have hb0 : 0 ≤ b' := by positivity
  have hb1 := BerryEsseen.VanBeek.third_moment_ge_one hμ
  set H := thirdMoment μ + 1 with hH
  have hH0 : 0 < H := by rw [hH]; linarith
  have key : ∀ k : ℕ, V * (20 * N) ^ 3 + b * (123 * k) ^ 3 ≤ a * (123 * k) ^ 2 * (20 * N) →
      (V : ℝ) / S0 ≤ a' * (123 / 20 * (k / N)) ^ 2 - b' * (123 / 20 * (k / N)) ^ 3 := by
    intro k hk
    have hk' : ((V * (20 * N) ^ 3 + b * (123 * k) ^ 3 : ℕ) : ℝ) ≤
        ((a * (123 * k) ^ 2 * (20 * N) : ℕ) : ℝ) :=
      Nat.cast_le.2 hk
    push_cast at hk'
    rw [hS]
    have e : a' * (123 / 20 * (k / N)) ^ 2 - b' * (123 / 20 * (k / N)) ^ 3 =
        ((a : ℝ) * (123 * k) ^ 2 * (20 * N) - b * (123 * k) ^ 3) / ((20 * N) ^ 3 * 10 ^ 12) := by
      rw [ha', hb']; field_simp
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have v0 := key i hv0
  have v1 := key (i + 1) hv1
  push_cast at v1
  have hV := unimodal (th := 123 / 20 * t) hb0 (by positivity)
    (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num)) v0 v1
  have hM := normSq_charFun_le hμ (a := a') (b := b') (c := (c' : ℝ) / 10 ^ 12) hb0 hval
    (s := 123 / 20 * t / H) (by positivity)
  rw [← hH] at hM
  refine hM.trans ?_
  rw [hS] at hV ⊢
  have e : 1 + (c' : ℝ) / 10 ^ 12 - 2 * a' * (123 / 20 * t / H) ^ 2 +
      2 * b' * H * (123 / 20 * t / H) ^ 3 =
      1 + (c' : ℝ) / 10 ^ 12 - 2 / H ^ 2 * (a' * (123 / 20 * t) ^ 2 - b' * (123 / 20 * t) ^ 3) := by
    field_simp; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 / H ^ 2)
  linarith

private lemma rowsOK_of_chk (hk : trigLoop dualChk 896 0 (2 * S0) S0 0 = true) {N : ℕ}
    {ws : List Row}
    {js : List ℕ} (hN : 0 < N) (hl : ws.length = N) (h : rowsChk N 0 ws js = true) : RowsOK N ws :=
        by
  have hr : ∀ i < N, ∃ j, (kChk N i (rw' ws i).1 = true ∧ pChk N i (rw' ws i).2.2.2 = true) ∧
      vChk N i j (rw' ws i).2.1 (rw' ws i).2.2.1 = true := fun i hi => by
    obtain ⟨j, hj⟩ := rowsChk_get h i (by omega)
    rw [zero_add] at hj
    unfold rowChk at hj
    rw [Bool.and_eq_true, Bool.and_eq_true] at hj
    exact ⟨j, hj⟩
  refine ⟨hl, ?_, fun i h0 hi => ?_, fun i hi h2 => ?_, fun i hi μ hμ t h1 h2 => ?_⟩
  · obtain ⟨j, hj⟩ := hr 0 hN
    exact kChk_zero hj.1.1
  · obtain ⟨j, hj⟩ := hr i hi
    cases hb : Nat.ble (2 * i) N with
    | true => exact kChk_left h0 hi hb hj.1.1
    | false => exact kChk_right h0 hi hb hj.1.1
  · obtain ⟨j, hj⟩ := hr i hi
    exact pChk_sound hN h2 hj.1.2
  · obtain ⟨j, hj⟩ := hr i hi
    exact vChk_sound hk hN hj.2 hμ h1 h2

end

/-! ### Sweeps and the master estimate -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma rw'_take {ws : List Row} {k i : ℕ} (hi : i < k) : rw' (ws.take k) i = rw' ws i := by
  unfold rw'; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi]

private lemma rw'_drop {ws : List Row} {k i : ℕ} : rw' (ws.drop k) i = rw' ws (k + i) := by
  unfold rw'; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma pU_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : pU t ≤ 1 := by
  have := pU_antitone le_rfl h0 h1
  refine this.trans (le_of_eq ?_); unfold pU; norm_num

/-- the tail term -/
private lemma tlU_ub {g u v : ℕ} {G z : ℝ} (hu : 0 < u) (hv : 0 < v) (hz : z = u / v) (hG0 : 0 ≤ G)
    (hG : G ≤ g / S0) : 1 / π * (G * rT z / 2) ≤ (tlU g u v : ℕ) / S0 := by
  have hS := S0R_pos
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hr : rT z = ((u * u * v + 5 * (u * v * v) + 2 * (v * v * v) : ℕ) : ℝ) /
      ((u * (u * u + 6 * (u * v) + 6 * (v * v)) : ℕ) : ℝ) := by
    rw [hz]; unfold rT; push_cast; field_simp
  have hp : 1 / π ≤ 318310 / 1000000 := by
    rw [div_le_div_iff₀ pi_pos (by norm_num)]
    have := pi_gt_d6; linarith
  set A := u * u * v + 5 * (u * v * v) + 2 * (v * v * v)
  set B := u * (u * u + 6 * (u * v) + 6 * (v * v)) with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
  have h1 := div_lt_succ (318310 * (g * A)) (b := 2000000 * B) (by positivity)
  have e : tlU g u v = 318310 * (g * A) / (2000000 * B) + 1 := rfl
  rw [e, le_div_iff₀ hS]; push_cast at h1 ⊢
  refine le_trans ?_ h1
  rw [hr]
  have h2 : G * S0 ≤ g := by rwa [le_div_iff₀ hS] at hG
  calc 1 / π * (G * ((A : ℝ) / B) / 2) * S0 = 1 / π * (G * S0 * (A / B) / 2) := by ring
    _ ≤ 318310 / 1000000 * (g * (A / B) / 2) := by gcongr
    _ = _ := by ring

/-- combination of the two sweeps with the master estimate -/
private lemma run_sound {N : ℕ} {ws : List Row} (hW : RowsOK N ws) (hN : 100 ≤ N) {k : ℕ}
    (hk1 : 1 ≤ k)
    (hk2 : 2 * k ≤ N) (h : IsStandardizedLaw μ) (n : ℕ+) {r T Th Tl α γ : ℝ} (hrd : r = √(n.1 : ℝ))
    (hTh : 0 < Th) (hThT : Th ≤ T) (hTTl : T ≤ Tl)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hw : ∀ t ∈ Ioo (0 : ℝ) ((k : ℝ) / N), ‖Qf μ (T * t / r)‖ ≤ (T * t / r) * (α + γ * (T * t) ^ 2))
    {nx mv qv : ℕ → Row → ℕ} {P : Par} {s0 : ℕ} {CF CG : ℝ}
    (hP : ParOK P (Th ^ 2 / (2 * N ^ 2)) (Tl ^ 2 / (2 * N ^ 2)) CF CG)
    (hCF : T ^ 3 / (3 * N ^ 3) ≤ CF) (hCG : T ^ 5 / (5 * N ^ 5) ≤ CG)
    (hmA : ∀ i < k, ∀ t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N), ‖charFun μ (T * t / r)‖ ^ (n.1 - 1) ≤
      (mA nx mv P (ws.take k) s0 i : ℝ) / S0)
    (sB : ℕ → ℕ) (hs0 : sB 0 = (stA nx mv P (ws.take k) s0 k).s)
    (hs1 : ∀ i < N - k, sB (i + 1) = nx (sB i) (rw' ws (k + i)))
    (hqB : ∀ i < N - k, ∀ t ∈ Ioo (((k + i : ℕ) : ℝ) / N) (((k + i : ℕ) + 1 : ℝ) / N),
      ‖charFun μ (T * t / r)‖ ^ n.1 ≤ (qv (sB (i + 1)) (rw' ws (k + i)) : ℕ) / S0) (x : ℝ) :
    let t := stA nx mv P (ws.take k) s0 k
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      1 / r * (α * (t.Z0 / S0 / N) + γ * (t.Z2 / S0 / N)) +
      Tl / T * ((t.P2 / S0 / 2) / N + k * Tl ^ 2 / (12 * N ^ 3)) +
      ((loopB nx qv (ws.drop k) t.s 0 : ℕ) : ℝ) / S0 / N +
      1 / π * (exp (-(Th * (k / N)) ^ 2 / 2) * rT ((Th * (k / N)) ^ 2 / 2) / 2) := by
  intro t
  have hS := S0R_pos
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hT0 : 0 < T := hTh.trans_le hThT
  have hn' : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 hn'
  have hlen : (ws.take k).length = k := by rw [List.length_take, hW.len]; omega
  set st := stA nx mv P (ws.take k) s0 with hst
  set mm : ℕ → ℝ := fun i => (mA nx mv P (ws.take k) s0 i : ℝ) / S0 with hmm
  have hmm0 : ∀ i, 0 ≤ mm i := fun i => by rw [hmm]; positivity
  -- comparison of the real increments
  have hFle : ∀ i, Fc T N mm i ≤ mm i * (CF * ((3 * (i * i + i) + 1 : ℕ) : ℝ)) := fun i => by
    unfold Fc
    refine mul_le_mul_of_nonneg_left ?_ (hmm0 i)
    have e : T ^ 3 * ((i + 1 : ℝ) ^ 3 - i ^ 3) / (3 * N ^ 3) =
        T ^ 3 / (3 * N ^ 3) * ((3 * (i * i + i) + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hCF (Nat.cast_nonneg _)
  have hGle : ∀ i, Gc T N mm i ≤
      mm i * (CG * ((5 * (i * i * (i * i + 2 * (i + 1)) + i) + 1 : ℕ) : ℝ)) :=
    fun i => by
      unfold Gc
      refine mul_le_mul_of_nonneg_left ?_ (hmm0 i)
      have e : T ^ 5 * ((i + 1 : ℝ) ^ 5 - i ^ 5) / (5 * N ^ 5) =
          T ^ 5 / (5 * N ^ 5) * ((5 * (i * i * (i * i + 2 * (i + 1)) + i) + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [e]; exact mul_le_mul_of_nonneg_right hCG (Nat.cast_nonneg _)
  have hstep := fun i (hi : i < k) =>
    stepA (nx := nx) (mv := mv) (ws := ws.take k) (s0 := s0) hP (i := i) (by rw [hlen]; exact hi)
  have hexp : ∀ i : ℕ, exp (-(T ^ 2 * (2 * i + 1) / (2 * N ^ 2))) ≤
      exp (-(Th ^ 2 / (2 * N ^ 2) * (2 * i + 1))) := fun i => by
    apply exp_le_exp.2
    have : Th ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hTh.le hThT 2
    rw [neg_le_neg_iff, div_mul_eq_mul_div]
    gcongr
  have hM := master h n (α := α) (γ := γ) hrd hTh hThT hTTl hN hk1 hk2 hα hγ
    (K := fun i => ((rw' ws i).1 : ℝ) / S0) (mm := mm)
    (Q := fun i => if i < k then 0 else (qv (sB (i - k + 1)) (rw' ws i) : ℕ) / S0)
    (J := fun i => ((st i).J : ℝ) / S0) (L := fun i => ((st i).L : ℝ) / S0)
    (G2 := fun i => (exp (-(Tl * (i / N)) ^ 2 / 2) + exp (-(Tl * ((i + 1) / N)) ^ 2 / 2)) / 2 +
      Tl ^ 2 / (12 * N ^ 2))
    hW.K0 (fun i h1 h2 => hW.K i h1 h2) hmm0 hmA
    (fun i h1 h2 t ht => by
      rw [ite_eq_right (by omega)]
      have := hqB (i - k) (by omega) t (by rw [Nat.add_sub_cancel' h1]; exact ht)
      rwa [Nat.add_sub_cancel' h1] at this)
    hw (by positivity) (by positivity) (fun i => by positivity) (fun i => by positivity)
    (fun i hi => by
      have h1 := (hstep i hi).1
      refine le_trans (add_le_add ?_ (hFle i)) h1
      exact mul_le_mul_of_nonneg_right (hexp i) (by positivity))
    (fun i hi => by
      have h1 := (hstep i hi).2.1
      refine le_trans (add_le_add ?_ (hGle i)) h1
      exact mul_le_mul_of_nonneg_right (hexp i) (by positivity))
    (fun i _ => le_rfl) x
  refine hM.trans ?_
  -- sums of the first sweep
  have hZ : ∀ m ≤ k, (∑ i ∈ Finset.range m, ((rw' ws i).1 : ℝ) / S0 * (((st i).J : ℝ) / S0 +
      Fc T N mm i)) ≤
      ((st m).Z0 : ℝ) / S0 ∧
      (∑ i ∈ Finset.range m, ((rw' ws i).1 : ℝ) / S0 * (((st i).L : ℝ) / S0 + Gc T N mm i)) ≤
      ((st m).Z2 : ℝ) / S0 ∧
      (∑ i ∈ Finset.range m, ((rw' ws i).2.2.2 : ℝ) / S0 * (exp (-(Tl ^ 2 / (2 * N ^ 2) * i ^ 2)) +
        exp (-(Tl ^ 2 / (2 * N ^ 2) * (i + 1) ^ 2)))) ≤ ((st m).P2 : ℝ) / S0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty]
      refine ⟨?_, ?_, ?_⟩ <;> positivity
    | succ m ih =>
      intro hm
      obtain ⟨a1, a2, a3⟩ := ih (by omega)
      obtain ⟨_, _, b1, b2, b3⟩ := hstep m (by omega)
      rw [rw'_take (by omega)] at b1 b2 b3
      have hK0 : (0 : ℝ) ≤ ((rw' ws m).1 : ℝ) / S0 := by positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.sum_range_succ]
        have := mul_le_mul_of_nonneg_left (add_le_add (le_refl (((st m).J : ℝ) / S0)) (hFle m)) hK0
        linarith
      · rw [Finset.sum_range_succ]
        have := mul_le_mul_of_nonneg_left (add_le_add (le_refl (((st m).L : ℝ) / S0)) (hGle m)) hK0
        linarith
      · rw [Finset.sum_range_succ]; linarith
  obtain ⟨z0, z2, p2⟩ := hZ k le_rfl
  rw [← Nat.Ico_zero_eq_range] at z0 z2 p2
  -- the second sweep
  have hdl : (ws.drop k).length = N - k := by rw [List.length_drop, hW.len]
  have hB := loopB_ub (nx := nx) (qv := qv) (ws := ws.drop k) (s := t.s) (A := 0)
    (q := fun i => (qv (sB (i + 1)) (rw' ws (k + i)) : ℕ) / S0) sB hs0
    (fun i hi => by rw [rw'_drop]; exact hs1 i (by rw [hdl] at hi; exact hi))
    (fun i hi => by rw [rw'_drop]; exact ⟨by positivity, le_rfl⟩)
  rw [hdl] at hB
  have hS3 : ∑ i ∈ Finset.Ico k N, ((rw' ws i).1 : ℝ) / S0 *
      (if i < k then 0 else ((qv (sB (i - k + 1)) (rw' ws i) : ℕ) : ℝ) / S0) ≤
      ((loopB nx qv (ws.drop k) t.s 0 : ℕ) : ℝ) / S0 := by
    refine le_trans (le_of_eq ?_) hB
    rw [Finset.sum_Ico_eq_sum_range, Nat.cast_zero, zero_div, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (by omega), rw'_drop]
    simp
  have e1 : ∑ i ∈ Finset.Ico 0 k,
      ((rw' ws i).1 : ℝ) / S0 * (1 / r * (α * (((st i).J : ℝ) / S0 + Fc T N mm i) +
      γ * (((st i).L : ℝ) / S0 + Gc T N mm i))) =
      1 / r * (α * (∑ i ∈ Finset.Ico 0 k, ((rw' ws i).1 : ℝ) / S0 * (((st i).J : ℝ) / S0 +
          Fc T N mm i)) +
      γ * (∑ i ∈ Finset.Ico 0 k, ((rw' ws i).1 : ℝ) / S0 * (((st i).L : ℝ) / S0 + Gc T N mm i))) :=
          by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hTl0 : 0 < Tl := hT0.trans_le hTTl
  have e2 : ∑ i ∈ Finset.Ico 0 k, pU (i / N) * ((exp (-(Tl * (i / N)) ^ 2 / 2) +
      exp (-(Tl * ((i + 1) / N)) ^ 2 / 2)) / 2 + Tl ^ 2 / (12 * N ^ 2)) ≤
      (t.P2 : ℝ) / S0 / 2 + k * (Tl ^ 2 / (12 * N ^ 2)) := by
    have h1 : ∀ i ∈ Finset.Ico 0 k, pU (i / N) * ((exp (-(Tl * (i / N)) ^ 2 / 2) +
        exp (-(Tl * ((i + 1) / N)) ^ 2 / 2)) / 2 + Tl ^ 2 / (12 * N ^ 2)) ≤
        ((rw' ws i).2.2.2 : ℝ) / S0 * (exp (-(Tl ^ 2 / (2 * N ^ 2) * i ^ 2)) +
        exp (-(Tl ^ 2 / (2 * N ^ 2) * (i + 1) ^ 2))) / 2 + Tl ^ 2 / (12 * N ^ 2) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hiN : (i : ℝ) / N ≤ 1 / 2 := by
        rw [div_le_iff₀ hN']; have : ((2 * i : ℕ) : ℝ) ≤ N :=
            by exact_mod_cast (by omega : 2 * i ≤ N)
        push_cast at this; linarith
      have a1 := hW.p i (by omega) (by omega)
      have a2 := pU_le_one (t := (i : ℝ) / N) (by positivity) hiN
      have ee1 : exp (-(Tl * (i / N)) ^ 2 / 2) = exp (-(Tl ^ 2 / (2 * N ^ 2) * i ^ 2)) := by
        congr 1; field_simp
      have ee2 : exp (-(Tl * ((i + 1) / N)) ^ 2 / 2) =
          exp (-(Tl ^ 2 / (2 * N ^ 2) * (i + 1) ^ 2)) := by
        congr 1; field_simp
      rw [ee1, ee2]
      set E := exp (-(Tl ^ 2 / (2 * N ^ 2) * i ^ 2)) + exp (-(Tl ^ 2 / (2 * N ^ 2) * (i + 1) ^ 2))
      have hE : 0 ≤ E := by positivity
      have b1 := mul_le_mul_of_nonneg_right a1 hE
      have b2 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ Tl ^ 2 / (12 * (N : ℝ) ^ 2))
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero]
    have := div_le_div_of_nonneg_right p2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · rw [e1]
    have a1 := mul_le_mul_of_nonneg_left z0 hα
    have a2 := mul_le_mul_of_nonneg_left z2 hγ
    have a3 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity : 0 ≤ 1 / r)
    have a4 := div_le_div_of_nonneg_right a3 hN'.le
    refine a4.trans (le_of_eq ?_); ring
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := div_le_div_of_nonneg_right e2 hN'.le
    refine this.trans (le_of_eq ?_); field_simp
  · exact div_le_div_of_nonneg_right hS3 hN'.le

end

/-! ### Modulus along the sweeps -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- continuation of the auxiliary state in the second sweep -/
private def chain (nx : ℕ → Row → ℕ) (ws : List Row) (k s : ℕ) : ℕ → ℕ
  | 0 => s
  | j + 1 => nx (chain nx ws k s j) (rw' ws (k + j))

private lemma qP_ub {H2 : ℕ} {w : Row} {H y : ℝ} (hH2 : 0 < H2) (hH : 0 < H)
    (hHH : H ^ 2 * 100000000 ≤ H2)
    (hy : y ≤ 1 + (w.2.1 : ℝ) / S0 - 2 / H ^ 2 * ((w.2.2.1 : ℝ) / S0)) : y ≤
        (qP H2 w : ℕ) / S0 := by
  have hS := S0R_pos
  have hH2' : (0 : ℝ) < H2 := by exact_mod_cast hH2
  have e : qP H2 w = (S0 + w.2.1) - (w.2.2.1 * 200000000) / H2 := rfl
  have h1 := sub_cast_ge (S0 + w.2.1) ((w.2.2.1 * 200000000) / H2)
  have h2 : (((w.2.2.1 * 200000000) / H2 : ℕ) : ℝ) ≤ 2 / H ^ 2 * w.2.2.1 := by
    refine (floor_le _ _).trans ?_
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hH2' (by positivity)]
    have := mul_le_mul_of_nonneg_left hHH (Nat.cast_nonneg (α := ℝ) w.2.2.1)
    nlinarith
  rw [e]
  refine hy.trans ?_
  rw [le_div_iff₀ hS]
  push_cast at h1
  refine le_trans ?_ h1
  have e2 : (1 + (w.2.1 : ℝ) / S0 - 2 / H ^ 2 * ((w.2.2.1 : ℝ) / S0)) * S0 =
      S0 + w.2.1 - 2 / H ^ 2 * w.2.2.1 := by field_simp
  rw [e2]; linarith

/-- the pointwise real-part inequality on the range used -/
private def RealPart : Prop := ∀ s : ℝ, 0 < s → s ≤ 3 / 2 → ∀ x : ℝ, 0 ≤ x →
  cos (s * x) - x / s * sin (s * x) ≤ 1 - x ^ 2 + 7 / 10 * s * (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2)

/-- AM–GM form of the integrand bound -/
private lemma Qf_le_mid (hk : RealPart) (h : IsStandardizedLaw μ)
    {s ρ : ℝ} (hs : 0 < s) (hs2 : s ≤ 3 / 2) (hρ : 0 < ρ) :
    ‖Qf μ s‖ ≤ s * ((ρ + W0 (thirdMoment μ) / ρ) / 2 + W2 (thirdMoment μ) / (2 * ρ) * s ^ 2) := by
  have h1 := normSq_Q_le h hs hs2 (hk s hs hs2)
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  set A := W0 (thirdMoment μ) + W2 (thirdMoment μ) * s ^ 2 with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; unfold W0 W2
    have : 0 ≤ (thirdMoment μ - 1) * (thirdMoment μ + 7 / 4) :=
        mul_nonneg (by linarith) (by linarith)
    positivity
  have h2 : (ρ + W0 (thirdMoment μ) / ρ) / 2 + W2 (thirdMoment μ) / (2 * ρ) * s ^ 2 =
      (ρ + A / ρ) / 2 := by
    rw [hA]; field_simp; ring
  rw [h2]
  have h3 : A ≤ ((ρ + A / ρ) / 2) ^ 2 := by
    have : A = ρ * (A / ρ) := by field_simp
    nlinarith [sq_nonneg (ρ - A / ρ)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg s))

private lemma Qf_le_big (h : IsStandardizedLaw μ) {s : ℝ} (hs : 0 < s) :
    ‖Qf μ s‖ ≤ s * ((thirdMoment μ / 2 + 1 / 8) + 1 / 2 * s ^ 2) := by
  refine (norm_Q_le h hs).trans (mul_le_mul_of_nonneg_left ?_ hs.le)
  nlinarith [sq_nonneg (s - 1 / 2)]

/-- modulus bounds along the first sweep, for fixed `n` -/
private lemma mA_P {N : ℕ} {ws : List Row} (hW : RowsOK N ws) {k H2 e : ℕ} (hkN : k ≤ N)
    (hH2 : 0 < H2)
    (h : IsStandardizedLaw μ) (hH : (thirdMoment μ + 1) ^ 2 * 100000000 ≤ H2) (he : e < 64)
        {P : Par}
    {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N)) :
    ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ e ≤
      (mA (nxP H2) (mvP H2 e) P (ws.take k) S0 i : ℝ) / S0 := by
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  have hlen : (ws.take k).length = k := by rw [List.length_take, hW.len]; omega
  have hpos : ∀ j ≤ k, 0 < (stA (nxP H2) (mvP H2 e) P (ws.take k) S0 j).s := by
    intro j hj
    cases j with
    | zero => exact S0_pos
    | succ j => rw [stA_succ (by omega)]; exact nw_pos _ _
  have hq := qP_ub (w := rw' ws i) hH2 (by linarith) hH (hW.m i (by omega) μ h t ht.1.le ht.2.le)
  have hw' : rw' (ws.take k) i = rw' ws i := by
    unfold rw'; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hi]
  have hs : (stA (nxP H2) (mvP H2 e) P (ws.take k) S0 (i + 1)).s =
      nw (qP H2 (rw' ws i)) (stA (nxP H2) (mvP H2 e) P (ws.take k) S0 i).s := by
    rw [stA_succ (by omega), hw']; rfl
  have hr := nw_ub (hpos i hi.le) hq
  rw [← hs] at hr
  have := mpow_ub (norm_nonneg _) hq hr he
  unfold mA mvP
  rw [hw', force_eq]; exact this

/-- modulus bounds along the second sweep, for fixed `n` -/
private lemma qB_P {N : ℕ} {ws : List Row} (hW : RowsOK N ws) {k H2 e s : ℕ} (hs0 : 0 < s)
    (hH2 : 0 < H2)
    (h : IsStandardizedLaw μ) (hH : (thirdMoment μ + 1) ^ 2 * 100000000 ≤ H2) (he : e < 64)
    {i : ℕ} (hi : i < N - k) {t : ℝ}
    (ht : t ∈ Ioo (((k + i : ℕ) : ℝ) / N) (((k + i : ℕ) + 1 : ℝ) / N)) :
    ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ e ≤
      (mvP H2 e (chain (nxP H2) ws k s (i + 1)) (rw' ws (k + i)) : ℕ) / S0 := by
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  have hpos : ∀ j, 0 < chain (nxP H2) ws k s j := by
    intro j
    cases j with
    | zero => exact hs0
    | succ j => exact nw_pos _ _
  have hq := qP_ub (w := rw' ws (k + i)) hH2 (by linarith) hH
    (hW.m (k + i) (by omega) μ h t ht.1.le ht.2.le)
  have hr := nw_ub (hpos i) hq
  have := mpow_ub (norm_nonneg _) hq hr he
  unfold mvP; rw [force_eq]; exact this

/-- parameters coming from rounded exponents -/
private lemma parOK_of {lh ll CF CG : ℝ} {zh zl nF dF nG dG : ℕ} (h1 : (zh : ℝ) / S0 ≤ lh)
    (h2 : (zl : ℝ) / S0 ≤ ll) (h3 : CF ≤ nF / dF) (h4 : CG ≤ nG / dG) (h5 : 0 < dF) (h6 : 0 < dG) :
    ParOK ⟨ex zh, ex zl, mu (ex zh) (ex zh), mu (ex zl) (ex zl), nF, dF, nG, dG⟩ lh ll CF CG := by
  have a1 := ex_ub h1
  have a2 := ex_ub h2
  refine ⟨a1, a2, ?_, ?_, h3, h4, h5, h6⟩
  · have := mu_ub (exp_pos _).le a1 a1
    refine le_trans (le_of_eq ?_) this
    rw [← exp_add]; congr 1; ring
  · have := mu_ub (exp_pos _).le a2 a2
    refine le_trans (le_of_eq ?_) this
    rw [← exp_add]; congr 1; ring

private lemma runA_eq (nx mv : ℕ → Row → ℕ) (zh zl nF dF nG dG k : ℕ) (ws : List Row) :
    runA nx mv zh zl nF dF nG dG (ws.take k) =
      stA nx mv ⟨ex zh, ex zl, mu (ex zh) (ex zh), mu (ex zl) (ex zl), nF, dF, nG,
          dG⟩ (ws.take k) S0 k := by
  unfold runA stA
  simp only [force_eq]
  have h := loopA_eq nx mv ⟨ex zh, ex zl, mu (ex zh) (ex zh), mu (ex zl) (ex zl), nF, dF, nG, dG⟩
    (ws.take k) ⟨0, S0, ex zh, ex zl, S0, S0, 0, 0, 0, 0, 0⟩
  rw [List.take_take, min_self]
  exact h

end

/-! ### Closing inequality for fixed `n` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

/-- real consequences of the final comparison -/
private lemma close_ineq {z0 z2 X A B : ℝ} (hz0 : 0 < z0) (hX : 0 < X)
    (h : z0 * (A * z0 + B * z2) ≤ X ^ 2) :
    (X / z0 + A / (X / z0)) / 2 * z0 + B / (2 * (X / z0)) * z2 ≤ X := by
  have e : (X / z0 + A / (X / z0)) / 2 * z0 + B / (2 * (X / z0)) * z2 =
      (X + z0 * (A * z0 + B * z2) / X) / 2 := by field_simp; ring
  rw [e]
  have : z0 * (A * z0 + B * z2) / X ≤ X := by rw [div_le_iff₀ hX]; nlinarith
  linarith

private lemma W0_mono {a b : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ b) : W0 a ≤ W0 b := by
  unfold W0
  have : (a - 1) * (a + 7 / 4) ≤ (b - 1) * (b + 7 / 4) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have : (a - 1) ^ 2 ≤ (b - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

private lemma W2_mono {a b : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ b) : W2 a ≤ W2 b := by
  unfold W2
  have : (a - 1) * (a + 7 / 4) ≤ (b - 1) * (b + 7 / 4) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- integer total dominates the Gaussian, remote and tail parts -/
private lemma tot_ub {N P2 S3 er tl : ℕ} {g3 TLr : ℝ} (hN : 0 < N) (h1 : g3 ≤ (er + 1 : ℕ) / S0)
    (h2 : TLr ≤ (tl : ℝ) / S0) :
    ((P2 : ℝ) / S0 / 2) / N + g3 + (S3 : ℝ) / S0 / N + TLr ≤
      (((P2 / 2 + 1 + S3) / N + 1 + (er + 1) + tl : ℕ) : ℝ) / S0 := by
  have hS := S0R_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have a1 := div_lt_succ P2 (b := 2) (by norm_num)
  have a2 := div_lt_succ (P2 / 2 + 1 + S3) hN
  have a3 : ((P2 : ℝ) / 2 + S3) / N ≤ ((P2 / 2 + 1 + S3 : ℕ) : ℝ) / N := by
    push_cast at a1 ⊢; gcongr
  have a4 : ((P2 : ℝ) / S0 / 2) / N + (S3 : ℝ) / S0 / N = ((P2 : ℝ) / 2 + S3) / N / S0 := by
    field_simp
  have a5 : ((P2 : ℝ) / 2 + S3) / N / S0 ≤ (((P2 / 2 + 1 + S3) / N : ℕ) + 1 : ℝ) / S0 := by
    gcongr; exact a3.trans a2
  push_cast at h1 ⊢
  have e : (((((P2 / 2 + 1 + S3) / N : ℕ) : ℝ) + 1 + ((er : ℝ) + 1) + tl)) / S0 =
      (((P2 / 2 + 1 + S3) / N : ℕ) + 1 : ℝ) / S0 + ((er : ℝ) + 1) / S0 + tl / S0 := by ring
  have h3 := add_le_add (add_le_add a5 h1) h2
  rw [← a4] at h3
  rw [e]; linarith

private lemma floor_scaled {a b : ℕ} {y : ℝ} (hy : (a : ℝ) / b = y * S0) :
    ((a / b : ℕ) : ℝ) / S0 ≤ y := by
  rw [div_le_iff₀ S0R_pos, ← hy]; exact floor_le a b

private lemma ceil_scaled {a b : ℕ} (hb : 0 < b) {y : ℝ} (hy : y * S0 ≤ (a : ℝ) / b) :
    y ≤ ((a / b + 1 : ℕ) : ℝ) / S0 := by
  rw [le_div_iff₀ S0R_pos]; push_cast; exact hy.trans (div_lt_succ a hb)

end

/-! ### Cells for fixed `n` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

set_option maxHeartbeats 1000000 in
-- The proof unfolds the whole evaluator and tracks some thirty named integer quantities.
/-- **Soundness of a cell for fixed `n`.** -/
private lemma cellP_sound (hkc : RealPart) {ws : List Row}
    (hW : RowsOK 400 ws) (h : IsStandardizedLaw μ) (n : ℕ+) (hn : n.1 < 64) {rn bl bh k : ℕ}
    (hrn : n.1 * (S0 * S0) ≤ rn * rn) (hbl : 10000 ≤ bl)
    (hc : cellP ws n.1 rn bl bh k = true) (hb1 : (bl : ℝ) / 10000 ≤ thirdMoment μ)
    (hb2 : thirdMoment μ ≤ (bh : ℝ) / 10000) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      4395 / 10000 * thirdMoment μ / √(n.1 : ℝ) := by
  have hS := S0R_pos
  have hS0 := S0_pos
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  set β := thirdMoment μ with hβ
  have hn' : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  obtain ⟨r, hrd⟩ : ∃ r, r = √(n.1 : ℝ) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 hn'
  have hr2 : r ^ 2 = n.1 := by rw [hrd]; exact Real.sq_sqrt hn'.le
  have hrr : r ≤ rn / S0 := by
    rw [le_div_iff₀ hS]
    have h1 : ((n.1 * (S0 * S0) : ℕ) : ℝ) ≤ ((rn * rn : ℕ) : ℝ) := Nat.cast_le.2 hrn
    push_cast at h1
    refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg rn) |>.2
    rw [mul_pow, hr2]; nlinarith
  -- unfold the checker
  unfold cellP at hc
  simp only [force_eq] at hc
  obtain ⟨Hl, hHl⟩ : ∃ Hl, Hl = bl + 10000 := ⟨_, rfl⟩
  obtain ⟨Hh, hHh⟩ : ∃ Hh, Hh = bh + 10000 := ⟨_, rfl⟩
  rw [← hHl, ← hHh, runA_eq] at hc
  obtain ⟨zh, hzh⟩ : ∃ z, z = 100000000 * (15129 * (n.1 * S0)) / (128000000 * (Hh * Hh)) := ⟨_, rfl⟩
  obtain ⟨zl, hzl⟩ : ∃ z, z = 100000000 * (15129 * (n.1 * S0)) / (128000000 * (Hl * Hl)) := ⟨_, rfl⟩
  rw [← hzh, ← hzl] at hc
  obtain ⟨P, hPd⟩ : ∃ P : Par, P = ⟨ex zh, ex zl, mu (ex zh) (ex zh), mu (ex zl) (ex zl),
    1860867 * n.1 * rn, 1536000000000 * Hl ^ 3, 2815305684300000000 * n.1 * n.1 * rn,
    163840000000000000000 * Hl ^ 5⟩ := ⟨_, rfl⟩
  rw [← hPd] at hc
  obtain ⟨t, htd⟩ : ∃ t, t = stA (nxP (Hh * Hh)) (mvP (Hh * Hh) (n.1 - 1)) P (ws.take k) S0 k :=
      ⟨_, rfl⟩
  rw [← htd] at hc
  obtain ⟨S3, hS3⟩ : ∃ q, q = loopB (nxP (Hh * Hh)) (mvP (Hh * Hh) n.1) (ws.drop k) t.s 0 :=
      ⟨_, rfl⟩
  obtain ⟨er, her⟩ : ∃ q, q = 100000000 * (15129 * (n.1 * (k * S0))) / (307200000000 * (Hl * Hl)) :=
    ⟨_, rfl⟩
  obtain ⟨tl, htl⟩ : ∃ q, q = tlU t.g (100000000 * (15129 * (n.1 * (k * k))))
      (128000000 * (Hh * Hh)) :=
    ⟨_, rfl⟩
  rw [← hS3, ← her, ← htl] at hc
  obtain ⟨tot, htot⟩ : ∃ q, q = (t.P2 / 2 + 1 + S3) / 400 + 1 + (er + 1) + tl := ⟨_, rfl⟩
  rw [← htot] at hc
  obtain ⟨X, hX⟩ : ∃ q, q = 43950000 * bl - (rn * tot / S0 + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ q, q = bh - 10000 := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ q, q = t.Z0 / 400 + 1 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ q, q = t.Z2 / 400 + 1 := ⟨_, rfl⟩
  rw [← hX, ← he, ← hz0, ← hz2] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have c1 := Nat.le_of_ble_eq_true c1
  have c2 := Nat.le_of_ble_eq_true c2
  have c3 := Nat.le_of_ble_eq_true c3
  have c4 := Nat.le_of_ble_eq_true c4
  have c5 := Nat.le_of_ble_eq_true c5
  -- real parameters
  set H := β + 1 with hH
  have hH0 : 0 < H := by rw [hH]; linarith
  have hbh : 10000 ≤ bh := by
    have : (10000 : ℝ) ≤ bh := by
      have := hb.trans hb2; rw [le_div_iff₀ (by norm_num)] at this; linarith
    exact_mod_cast this
  have hHl0 : (0 : ℝ) < Hl := by rw [hHl]; push_cast; positivity
  have hHh0 : (0 : ℝ) < Hh := by rw [hHh]; push_cast; positivity
  have hHl' : (Hl : ℝ) / 10000 ≤ H := by rw [hHl, hH]; push_cast; rw [add_div]; linarith
  have hHh' : H ≤ (Hh : ℝ) / 10000 := by rw [hHh, hH]; push_cast; rw [add_div]; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast c4
  obtain ⟨T, hT⟩ : ∃ T, T = 123 / 20 * r / H := ⟨_, rfl⟩
  obtain ⟨Th, hTh⟩ : ∃ T, T = 123 / 20 * r / ((Hh : ℝ) / 10000) := ⟨_, rfl⟩
  obtain ⟨Tl, hTl⟩ : ∃ T, T = 123 / 20 * r / ((Hl : ℝ) / 10000) := ⟨_, rfl⟩
  have hTh0 : 0 < Th := by rw [hTh]; positivity
  have hThT : Th ≤ T := by rw [hT, hTh]; gcongr
  have hTTl : T ≤ Tl := by rw [hT, hTl]; gcongr
  have hT0 : 0 < T := hTh0.trans_le hThT
  have hTl0 : 0 < Tl := hT0.trans_le hTTl
  have hHh2 : 0 < Hh * Hh := by have : 0 < Hh := by rw [hHh]; omega
                                positivity
  have hHl2 : 0 < Hl := by rw [hHl]; omega
  have hrn3 : Tl ^ 3 ≤ (123 / 20) ^ 3 * (n.1 * (rn / S0)) / ((Hl : ℝ) / 10000) ^ 3 := by
    rw [hTl, div_pow, mul_pow]
    have : r ^ 3 = n.1 * r := by rw [← hr2]; ring
    rw [this]; gcongr
  have hrn5 : Tl ^ 5 ≤ (123 / 20) ^ 5 * (n.1 * n.1 * (rn / S0)) / ((Hl : ℝ) / 10000) ^ 5 := by
    rw [hTl, div_pow, mul_pow]
    have : r ^ 5 = n.1 * n.1 * r := by rw [← hr2]; ring
    rw [this]; gcongr
  have hSe : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hP : ParOK P (Th ^ 2 / (2 * ((400 : ℕ) : ℝ) ^ 2)) (Tl ^ 2 / (2 * ((400 : ℕ) : ℝ) ^ 2))
      (T ^ 3 / (3 * ((400 : ℕ) : ℝ) ^ 3)) (T ^ 5 / (5 * ((400 : ℕ) : ℝ) ^ 5)) := by
    rw [hPd]
    refine parOK_of ?_ ?_ ?_ ?_ (by positivity) (by positivity)
    · rw [hzh]; refine floor_scaled ?_
      rw [hTh, div_pow, mul_pow, hr2]; push_cast; field_simp; norm_num
    · rw [hzl]; refine floor_scaled ?_
      rw [hTl, div_pow, mul_pow, hr2]; push_cast; field_simp; norm_num
    · have h1 : T ^ 3 ≤ Tl ^ 3 := pow_le_pow_left₀ hT0.le hTTl 3
      have h2 := div_le_div_of_nonneg_right (h1.trans hrn3)
        (by positivity : (0 : ℝ) ≤ 3 * ((400 : ℕ) : ℝ) ^ 3)
      refine h2.trans (le_of_eq ?_)
      rw [hSe]; push_cast; field_simp; ring
    · have h1 : T ^ 5 ≤ Tl ^ 5 := pow_le_pow_left₀ hT0.le hTTl 5
      have h2 := div_le_div_of_nonneg_right (h1.trans hrn5)
        (by positivity : (0 : ℝ) ≤ 5 * ((400 : ℕ) : ℝ) ^ 5)
      refine h2.trans (le_of_eq ?_)
      rw [hSe]; push_cast; field_simp; ring
  have hHsq : (thirdMoment μ + 1) ^ 2 * 100000000 ≤ ((Hh * Hh : ℕ) : ℝ) := by
    rw [← hβ, ← hH]; push_cast
    have := pow_le_pow_left₀ hH0.le hHh' 2
    have e4 : (10000 : ℝ) ^ 2 = 100000000 := by norm_num
    rw [div_pow, le_div_iff₀ (by norm_num), e4] at this
    rw [← sq (Hh : ℝ)]; exact this
  have harg : ∀ t : ℝ, T * t / r = 123 / 20 * t / (thirdMoment μ + 1) := fun t => by
    rw [hT, ← hβ, ← hH]; field_simp
  -- scaled outputs
  have hz0' : (t.Z0 : ℝ) / S0 / ((400 : ℕ) : ℝ) ≤ (z0 : ℝ) / S0 := by
    have := div_lt_succ t.Z0 (b := 400) (by norm_num)
    rw [hz0]; push_cast at this ⊢
    rw [div_right_comm]; gcongr
  have hz2' : (t.Z2 : ℝ) / S0 / ((400 : ℕ) : ℝ) ≤ (z2 : ℝ) / S0 := by
    have := div_lt_succ t.Z2 (b := 400) (by norm_num)
    rw [hz2]; push_cast at this ⊢
    rw [div_right_comm]; gcongr
  have hz0p : (0 : ℝ) < (z0 : ℝ) / S0 := by
    have : 0 < z0 := by rw [hz0]; omega
    have : (0 : ℝ) < z0 := by exact_mod_cast this
    positivity
  have hXp : (0 : ℝ) < (X : ℝ) / S0 := by
    have : (0 : ℝ) < X := by exact_mod_cast c1
    positivity
  set Xr := (X : ℝ) / S0 with hXr
  set z0r := (z0 : ℝ) / S0 with hz0r
  set z2r := (z2 : ℝ) / S0 with hz2r
  have hρ : 0 < Xr / z0r := div_pos hXp hz0p
  have hW0p : 0 ≤ W0 β := by
    unfold W0; have := mul_nonneg (by linarith : 0 ≤ β - 1) (by
        linarith : 0 ≤ β + 7 / 4); positivity
  have hW2p : 0 ≤ W2 β := by
    unfold W2; have := mul_nonneg (by linarith : 0 ≤ β - 1) (by
        linarith : 0 ≤ β + 7 / 4); positivity
  have hM := run_sound hW (by norm_num) c4 (by omega) h n (r := r) (T := T) (Th := Th) (Tl := Tl)
    (α := (Xr / z0r + W0 β / (Xr / z0r)) / 2) (γ := W2 β / n.1 / (2 * (Xr / z0r))) hrd
    hTh0 hThT hTTl (by positivity) (by positivity)
    (fun t ht => by
      have ht0 := ht.1
      have hs : 0 < T * t / r := by positivity
      have hs2 : T * t / r ≤ 3 / 2 := by
        rw [harg, div_le_iff₀ (by rw [← hβ, ← hH]; exact hH0)]
        have h1 := ht.2.le
        rw [← hβ, ← hH]
        have c3' : ((410000 * k : ℕ) : ℝ) ≤ ((4000 * Hl : ℕ) : ℝ) := Nat.cast_le.2 c3
        push_cast at c3' h1
        have h2 : (Hl : ℝ) ≤ 10000 * H := by rw [div_le_iff₀ (by norm_num)] at hHl'; linarith
        linarith
      refine (Qf_le_mid hkc h hs hs2 hρ).trans (le_of_eq ?_)
      rw [← hβ, div_pow (T * t), hr2]; field_simp)
    hP le_rfl le_rfl
    (fun i hi t ht => by
      rw [harg]
      exact mA_P hW (by omega) hHh2 h hHsq (by omega) hi (by exact ht))
    (chain (nxP (Hh * Hh)) ws k t.s) (by rw [htd]; rfl) (fun i _ => rfl)
    (fun i hi t' ht => by
      rw [harg]
      refine qB_P hW ?_ hHh2 h hHsq hn hi ht
      rw [htd]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [stA_succ (by rw [List.length_take, hW.len]; omega)]
      exact nw_pos _ _) x
  simp only at hM
  rw [← htd, ← hS3] at hM
  refine hM.trans ?_
  -- total of the remaining terms
  have hg3 : (k : ℝ) * Tl ^ 2 / (12 * ((400 : ℕ) : ℝ) ^ 3) ≤ ((er + 1 : ℕ) : ℝ) / S0 := by
    rw [her]; refine ceil_scaled (by positivity) (le_of_eq ?_)
    rw [hTl, div_pow, mul_pow, hr2]; push_cast; field_simp; norm_num
  have htlr : 1 / π * (exp (-(Th * ((k : ℝ) / ((400 : ℕ) : ℝ))) ^ 2 / 2) *
      rT ((Th * ((k : ℝ) / ((400 : ℕ) : ℝ))) ^ 2 / 2) / 2) ≤ (tl : ℝ) / S0 := by
    rw [htl]
    refine tlU_ub (by have := n.2; positivity) (by positivity) ?_ (exp_pos _).le ?_
    · rw [hTh, mul_pow, div_pow, mul_pow, hr2]; push_cast; field_simp; norm_num
    · have := (invA (nx := nxP (Hh * Hh)) (mv := mvP (Hh * Hh) (n.1 - 1)) (ws := ws.take k) (s0 :=
          S0)
        hP k (by rw [List.length_take, hW.len]; omega)).hg
      rw [← htd] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; push_cast; field_simp
  have htotr := tot_ub (P2 := t.P2) (S3 := S3) (N := 400) (by norm_num) hg3 htlr
  rw [← htot] at htotr
  have hTr : Tl / T = H / ((Hl : ℝ) / 10000) := by rw [hTl, hT]; field_simp
  have hTr1 : 1 ≤ Tl / T := by rw [le_div_iff₀ hT0]; linarith
  -- the closing inequality for `X`
  have hXle : r * ((tot : ℝ) / S0) + Xr ≤ 4395 / 10000 * ((bl : ℝ) / 10000) := by
    have h1 := div_lt_succ (rn * tot) S0_pos
    have h2 : rn * tot / S0 + 1 ≤ 43950000 * bl := by omega
    have h3 : (X : ℝ) = 43950000 * bl - (((rn * tot / S0 : ℕ) : ℝ) + 1) := by
      rw [hX, Nat.cast_sub h2]; push_cast; ring
    have h4 : r * ((tot : ℝ) / S0) ≤ ((rn * tot : ℕ) : ℝ) / S0 / S0 := by
      push_cast
      calc r * ((tot : ℝ) / S0) ≤ rn / S0 * (tot / S0) := by gcongr
        _ = _ := by field_simp
    have h5 := div_le_div_of_nonneg_right h1 hS.le
    have h6 : Xr = 43950000 * bl / S0 - (((rn * tot / S0 : ℕ) : ℝ) + 1) / S0 := by
      rw [hXr, h3, sub_div]
    have h7 : (43950000 : ℝ) * bl / S0 = 4395 / 10000 * ((bl : ℝ) / 10000) := by
      rw [hSe]; ring
    rw [h6, h7]; linarith
  have hW0le : W0 β ≤ ((25 * (e * (e + 27500)) + 49 * (e * e) : ℕ) : ℝ) / 10000000000 := by
    refine (W0_mono hb hb2).trans (le_of_eq ?_)
    have : (bh : ℝ) = e + 10000 := by rw [he, Nat.cast_sub hbh]; push_cast; ring
    unfold W0; rw [this]; push_cast; ring
  have hW2le : W2 β ≤ ((207 * (e * (e + 27500)) + 10000000000 : ℕ) : ℝ) / 90000000000 := by
    refine (W2_mono hb hb2).trans (le_of_eq ?_)
    have : (bh : ℝ) = e + 10000 := by rw [he, Nat.cast_sub hbh]; push_cast; ring
    unfold W2; rw [this]; push_cast; ring
  have hmain : z0r * (W0 β * z0r + W2 β / n.1 * z2r) ≤ Xr ^ 2 := by
    have h1 : ((z0 * (9 * n.1 * (25 * (e * (e + 27500)) + 49 * (e * e)) * z0 +
        (207 * (e * (e + 27500)) + 10000000000) * z2) : ℕ) : ℝ) ≤
        ((90000000000 * (n.1 * (X * X)) : ℕ) : ℝ) := Nat.cast_le.2 c2
    obtain ⟨w0, hw0⟩ : ∃ w, w = 25 * (e * (e + 27500)) + 49 * (e * e) := ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w, w = 207 * (e * (e + 27500)) + 10000000000 := ⟨_, rfl⟩
    rw [← hw0] at hW0le h1
    rw [← hw2] at hW2le h1
    push_cast at h1
    have h2 : z0r * (W0 β * z0r + W2 β / n.1 * z2r) ≤
        z0r * ((w0 : ℝ) / 10000000000 * z0r + (w2 : ℝ) / 90000000000 / n.1 * z2r) := by gcongr
    refine h2.trans ?_
    have h3 : z0r * ((w0 : ℝ) / 10000000000 * z0r + (w2 : ℝ) / 90000000000 / n.1 * z2r) =
        (z0 * (9 * n.1 * w0 * z0 + w2 * z2)) / (90000000000 * n.1 * (S0 * S0)) := by
      rw [hz0r, hz2r]; field_simp; ring
    have h4 : Xr ^ 2 = (90000000000 * (n.1 * (X * X))) / (90000000000 * n.1 * (S0 * S0)) := by
      rw [hXr]; field_simp
    rw [h3, h4]; gcongr
  have hcl := close_ineq hz0p hXp hmain
  -- conclusion
  have hf1 : 1 / r * ((Xr / z0r + W0 β / (Xr / z0r)) / 2 * ((t.Z0 : ℝ) / S0 / ((400 : ℕ) : ℝ)) +
      W2 β / n.1 / (2 * (Xr / z0r)) * ((t.Z2 : ℝ) / S0 / ((400 : ℕ) : ℝ))) ≤ 1 / r * Xr := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ hcl
    gcongr
  have hP2p : 0 ≤ (t.P2 : ℝ) / S0 / 2 / ((400 : ℕ) : ℝ) + k * Tl ^ 2 / (12 * ((400 : ℕ) : ℝ) ^ 3) :=
      by
    positivity
  have hS3p : 0 ≤ (S3 : ℝ) / S0 / ((400 : ℕ) : ℝ) := by positivity
  have hTLp : 0 ≤ 1 / π * (exp (-(Th * ((k : ℝ) / ((400 : ℕ) : ℝ))) ^ 2 / 2) *
      rT ((Th * ((k : ℝ) / ((400 : ℕ) : ℝ))) ^ 2 / 2) / 2) := by
    have : 0 ≤ rT ((Th * ((k : ℝ) / ((400 : ℕ) : ℝ))) ^ 2 / 2) := by unfold rT; positivity
    positivity
  have hrest := mul_le_mul_of_nonneg_left htotr (by linarith : 0 ≤ Tl / T)
  have hfin : 1 / r * Xr + Tl / T * ((tot : ℝ) / S0) ≤ 4395 / 10000 * β / r := by
    have h1 : Tl / T ≤ β / ((bl : ℝ) / 10000) := by
      have hbl0 : (0 : ℝ) < bl := by exact_mod_cast (by omega : 0 < bl)
      rw [hTr, div_le_div_iff₀ (by positivity) (by positivity), hH, hHl]; push_cast
      have e1 : (β + 1) * ((bl : ℝ) / 10000) = β * ((bl : ℝ) / 10000) + (bl : ℝ) / 10000 := by ring
      have e2 : β * (((bl : ℝ) + 10000) / 10000) = β * ((bl : ℝ) / 10000) + β := by ring
      rw [e1, e2]; linarith only [hb1]
    have hbl0 : (0 : ℝ) < (bl : ℝ) / 10000 := by
      have : (0 : ℝ) < bl := by exact_mod_cast (by omega : 0 < bl)
      positivity
    have h2 : (tot : ℝ) / S0 ≤ (4395 / 10000 * ((bl : ℝ) / 10000) - Xr) / r := by
      rw [le_div_iff₀ hr]; linarith
    have h3 : Tl / T * ((tot : ℝ) / S0) ≤ β / ((bl : ℝ) / 10000) *
        ((4395 / 10000 * ((bl : ℝ) / 10000) - Xr) / r) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : β / ((bl : ℝ) / 10000) * ((4395 / 10000 * ((bl : ℝ) / 10000) - Xr) / r) =
        4395 / 10000 * β / r - β / ((bl : ℝ) / 10000) * Xr / r := by field_simp
    have h5 : 1 * Xr / r ≤ β / ((bl : ℝ) / 10000) * Xr / r := by
      gcongr; rw [le_div_iff₀ hbl0]; linarith
    rw [h4] at h3
    have h6 : 1 / r * Xr = 1 * Xr / r := by ring
    rw [h6]; linarith
  rw [← hrd]
  refine le_trans ?_ hfin
  have h9 := mul_le_mul_of_nonneg_right hTr1 (add_nonneg hS3p hTLp)
  rw [one_mul] at h9
  rw [add_assoc _ ((S3 : ℝ) / S0 / ((400 : ℕ) : ℝ)) _, mul_add] at hrest
  linarith only [h9, hrest, hf1]

end

/-! ### Closing inequality for large `n` -/

section
open Real

private lemma quad_nonneg {p0 p1 p2 y : ℝ} (h0 : 0 ≤ p0) (h2 : 0 ≤ p2)
    (h1 : 0 ≤ p1 ∨ p1 ^ 2 ≤ 4 * p0 * p2)
    (hy : 0 ≤ y) : 0 ≤ p0 + p1 * y + p2 * y ^ 2 := by
  rcases h1 with h1 | h1
  · positivity
  · rcases eq_or_lt_of_le h2 with h | h
    · rw [← h] at h1
      have : p1 = 0 := by nlinarith
      rw [← h, this]; simpa using h0
    · have : 0 ≤ 4 * p2 * (p0 + p1 * y + p2 * y ^ 2) := by nlinarith [sq_nonneg (2 * p2 * y + p1)]
      exact nonneg_of_mul_nonneg_right this (by positivity)

private lemma W2_le {b : ℝ} (hb : 1 ≤ b) : W2 b ≤ (b + 1) ^ 2 *
    (1 / 36 + 131 / 1000 * (b - 1)) := by
  unfold W2
  obtain ⟨e, he⟩ : ∃ e, e = b - 1 := ⟨_, rfl⟩
  have hb' : b = 1 + e := by linarith
  have he0 : 0 ≤ e := by linarith
  subst hb'
  have : (1 + e + 1) ^ 2 * (1 / 36 + 131 / 1000 * (1 + e - 1)) -
      (23 / 100 * ((1 + e - 1) * (1 + e + 7 / 4)) + 1 / 9) =
      e * (47 / 18000) + e ^ 2 * (362 / 1125) + 131 / 1000 * e ^ 3 := by ring
  have h2 : 0 ≤ e * (47 / 18000) + e ^ 2 * (362 / 1125) + 131 / 1000 * e ^ 3 := by positivity
  linarith

/-- closing inequality, third moment at least `3` -/
private lemma finE_big {A z0 z2 ah e : ℕ} (h : finE A z0 z2 ah e = true) {β w : ℝ} (hβ : 3 ≤ β)
    (hw : w ≤ ((ah * ah * z2 / 100000000 + 1 : ℕ) : ℝ) / S0) :
    (β + 1) * ((A : ℝ) / S0) + ((β / 2 + 1 / 8) * ((z0 : ℝ) / S0) + w / 32) ≤ 4395 / 10000 * β := by
  have hS := S0R_pos
  unfold finE at h
  rw [force_eq] at h
  revert h hw
  generalize ah * ah * z2 / 100000000 + 1 = wn
  intro h hw
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1.1
  have h2 := Nat.le_of_ble_eq_true h.1.2
  clear h
  have h1' : ((128 * A + 52 * z0 + wn : ℕ) : ℝ) ≤ ((42192000000000 : ℕ) : ℝ) := Nat.cast_le.2 h1
  have h2' : ((2 * A + z0 : ℕ) : ℝ) ≤ ((879000000000 : ℕ) : ℝ) := Nat.cast_le.2 h2
  clear h1 h2
  push_cast at h1' h2'
  rw [S0_real] at hw ⊢
  have k1 : 128 * ((A : ℝ) / 10 ^ 12) + 52 * ((z0 : ℝ) / 10 ^ 12) + (wn : ℝ) / 10 ^ 12 ≤
      42192 / 1000 := by
    linarith
  have k2 : 2 * ((A : ℝ) / 10 ^ 12) + (z0 : ℝ) / 10 ^ 12 ≤ 879 / 1000 := by linarith
  have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ β - 3)
  linarith

/-- closing inequality, third moment at most `3` -/
private lemma finE_mid {A z0 z2 ah e : ℕ} (h : finE A z0 z2 ah e = true) (he : e < 20000) {β w : ℝ}
    (hβ : 1 ≤ β) (hβe : (e : ℝ) / 10000 ≤ β - 1)
    (hw : w ≤ ((ah * ah * z2 / 100000000 + 1 : ℕ) : ℝ) / S0) :
    0 < 4395 / 10000 * β - (β + 1) * ((A : ℝ) / S0) ∧
    (z0 : ℝ) / S0 * (W0 β * ((z0 : ℝ) / S0) + (1 / 36 + 131 / 1000 * (β - 1)) * w) ≤
      (4395 / 10000 * β - (β + 1) * ((A : ℝ) / S0)) ^ 2 := by
  have hS := S0R_pos
  unfold finE at h
  rw [force_eq] at h
  revert h hw
  generalize ah * ah * z2 / 100000000 + 1 = wn
  intro h hw
  rw [Bool.and_eq_true] at h
  have h := h.2
  rw [Bool.or_eq_true] at h
  have h := h.resolve_left (by rw [Nat.ble_eq]; omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have h1 : (A : ℝ) ≤ ((439500000000 : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_of_ble_eq_true h1)
  have h2 : ((A * (20000 + e) + 1 : ℕ) : ℝ) ≤ ((439500000000 * (10000 + e) : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.le_of_ble_eq_true h2)
  have hz : ∀ {p q : ℤ}, p ≤ q → (p : ℝ) ≤ (q : ℝ) := fun h => Int.cast_le.2 h
  have h3 := hz h3
  have h4 := hz h4
  have h5 := h5.imp hz hz
  clear hz
  push_cast at h1 h2 h3 h4 h5
  rw [S0_real] at hw ⊢
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (A : ℝ) / 10 ^ 12 := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ a : ℝ, a = (z0 : ℝ) / 10 ^ 12 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ a : ℝ, a = (wn : ℝ) / 10 ^ 12 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ a : ℝ, a = (e : ℝ) / 10000 := ⟨_, rfl⟩
  have ha' : (A : ℝ) = 10 ^ 12 * a := by rw [ha]; field_simp
  have hz' : (z0 : ℝ) = 10 ^ 12 * z := by rw [hzd]; field_simp
  have hv' : (wn : ℝ) = 10 ^ 12 * v := by rw [hv]; field_simp
  have hη' : (e : ℝ) = 10000 * η := by rw [hη]; field_simp
  have hz0 : 0 ≤ z := by rw [hzd]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  rw [ha', hη'] at h2
  rw [ha'] at h1
  rw [ha', hz', hv', hη'] at h3 h5
  rw [ha', hz'] at h4
  rw [← ha, ← hzd]
  rw [← hv] at hw
  rw [← hη] at hβe
  obtain ⟨y, hy⟩ : ∃ y, y = β - 1 - η := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  have hb : β = 1 + η + y := by linarith
  have x0pos : 0 < 4395 / 10000 * (1 + η) - a * (2 + η) := by linarith
  have c1pos : 0 ≤ 4395 / 10000 - a := by linarith
  set x0 := 4395 / 10000 * (1 + η) - a * (2 + η) with hx0
  set c1 := 4395 / 10000 - a with hc1
  set p0 := x0 ^ 2 - z ^ 2 * (74 / 100 * η ^ 2 + 6875 / 10000 * η) - z * v * (1 / 36 +
      131 / 1000 * η) with hp0
  set p1 := 2 * x0 * c1 - z ^ 2 * (148 / 100 * η + 6875 / 10000) - 131 / 1000 * z * v with hp1
  set p2 := c1 ^ 2 - 74 / 100 * z ^ 2 with hp2
  have g0 : 0 ≤ p0 := by
    have : 0 ≤ 36 * 10 ^ 12 * 10 ^ 24 * p0 := by
      refine h3.trans (le_of_eq ?_); rw [hp0, hx0]; ring
    exact nonneg_of_mul_nonneg_right this (by norm_num)
  have g2 : 0 ≤ p2 := by
    have : 0 ≤ 36 * 10 ^ 12 * 10 ^ 24 * p2 := by
      refine h4.trans (le_of_eq ?_); rw [hp2, hc1]; ring
    exact nonneg_of_mul_nonneg_right this (by norm_num)
  have g1 : 0 ≤ p1 ∨ p1 ^ 2 ≤ 4 * p0 * p2 := by
    refine h5.imp (fun h => ?_) (fun h => ?_)
    · have : 0 ≤ 36 * 10 ^ 12 * 10 ^ 24 * p1 := by
        refine h.trans (le_of_eq ?_); rw [hp1, hx0, hc1]; ring
      exact nonneg_of_mul_nonneg_right this (by norm_num)
    · have h6 : (36 * 10 ^ 12 * 10 ^ 24 : ℝ) ^ 2 * p1 ^ 2 ≤
          (36 * 10 ^ 12 * 10 ^ 24 : ℝ) ^ 2 * (4 * p0 * p2) := by
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · rw [hp1, hx0, hc1]; ring
        · rw [hp0, hp2, hx0, hc1]; ring
      exact le_of_mul_le_mul_left h6 (by norm_num)
  have q := quad_nonneg g0 g2 g1 hy0
  have eX : 4395 / 10000 * β - (β + 1) * a = x0 + c1 * y := by rw [hb, hx0, hc1]; ring
  rw [eX]
  refine ⟨by have := mul_nonneg c1pos hy0; linarith, ?_⟩
  have e1 : (x0 + c1 * y) ^ 2 - z * (W0 β * z + (1 / 36 + 131 / 1000 * (β - 1)) * v) =
      p0 + p1 * y + p2 * y ^ 2 := by
    rw [hp0, hp1, hp2, hb]; unfold W0; ring
  have h7 : z * (W0 β * z + (1 / 36 + 131 / 1000 * (β - 1)) * w) ≤
      z * (W0 β * z + (1 / 36 + 131 / 1000 * (β - 1)) * v) := by
    have : 0 ≤ 1 / 36 + 131 / 1000 * (β - 1) := by linarith
    gcongr
  linarith

end

/-! ### Closing argument for large `n` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- closing argument common to the large-`n` ranges -/
private lemma close_family (hkc : RealPart) (h : IsStandardizedLaw μ) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hr2 : r ^ 2 = n) {A z0 z2 ah e : ℕ} (hfin : finE A z0 z2 ah e = true) (hz0 : 0 < z0)
    (ha2 : (thirdMoment μ + 1) / r ≤ (ah : ℝ) / 10000) (he2 : thirdMoment μ < 3 → e < 20000)
    (heb : thirdMoment μ < 3 → (e : ℝ) / 10000 ≤ thirdMoment μ - 1) {T t0 D : ℝ} (hT0 : 0 < T)
    (hs3 : thirdMoment μ < 3 → ∀ t ∈ Ioo (0 : ℝ) t0, T * t / r ≤ 3 / 2)
    (hred : ∀ α γ : ℝ, 0 ≤ α → 0 ≤ γ →
      (∀ t ∈ Ioo (0 : ℝ) t0, ‖Qf μ (T * t / r)‖ ≤ (T * t / r) * (α + γ * (T * t) ^ 2)) →
      D ≤ 1 / r * (α * ((z0 : ℝ) / S0) + γ * ((z2 : ℝ) / S0)) +
        (thirdMoment μ + 1) / r * ((A : ℝ) / S0)) :
    D ≤ 4395 / 10000 * thirdMoment μ / r := by
  have hS := S0R_pos
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  set β := thirdMoment μ with hβ
  set H := β + 1 with hH
  have hH0 : 0 < H := by rw [hH]; linarith
  have hn' : (0 : ℝ) < n := by rw [← hr2]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = H / r := ⟨_, rfl⟩
  rw [← ha] at ha2 hred
  have ha0 : 0 < a := by rw [ha]; positivity
  have hHa : H = a * r := by rw [ha]; field_simp
  have hHn : H ^ 2 = a ^ 2 * n := by rw [hHa, mul_pow, hr2]
  have hz0p : (0 : ℝ) < (z0 : ℝ) / S0 := by
    have : (0 : ℝ) < z0 := by exact_mod_cast hz0
    positivity
  set z0r := (z0 : ℝ) / S0 with hz0r
  set z2r := (z2 : ℝ) / S0 with hz2r
  have hz2p : 0 ≤ z2r := by rw [hz2r]; positivity
  obtain ⟨w, hwd⟩ : ∃ w, w = ((ah : ℝ) / 10000) ^ 2 * z2r := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hwd]; positivity
  have hw : w ≤ ((ah * ah * z2 / 100000000 + 1 : ℕ) : ℝ) / S0 := by
    refine ceil_scaled (by norm_num) (le_of_eq ?_)
    have e1 : (z2 : ℝ) / S0 * S0 = z2 := by field_simp
    rw [hwd, hz2r, mul_assoc, e1]; push_cast; ring
  have hninv : 1 / (n : ℝ) * z2r ≤ w / H ^ 2 := by
    rw [hHn, hwd, le_div_iff₀ (by positivity)]
    calc 1 / (n : ℝ) * z2r * (a ^ 2 * n) = a ^ 2 * z2r := by field_simp
      _ ≤ _ := by gcongr
  have hred' : ∀ α γ : ℝ, 0 ≤ α → 0 ≤ γ →
      (∀ t ∈ Ioo (0 : ℝ) t0, ‖Qf μ (T * t / r)‖ ≤ (T * t / r) * (α + γ * (T * t) ^ 2)) →
      H * ((A : ℝ) / S0) + (α * z0r + γ * z2r) ≤ 4395 / 10000 * β → D ≤ 4395 / 10000 * β / r := by
    intro α γ hα hγ hwb hclose
    have h1 := hred α γ hα hγ hwb
    have h11 : a * ((A : ℝ) / S0) = 1 / r * (H * ((A : ℝ) / S0)) := by rw [ha]; ring
    have h12 := mul_le_mul_of_nonneg_left hclose (by positivity : 0 ≤ 1 / r)
    have h13 : 1 / r * (4395 / 10000 * β) = 4395 / 10000 * β / r := by ring
    rw [h13, mul_add] at h12
    linarith only [h1, h11, h12]
  have hTt : ∀ t ∈ Ioo (0 : ℝ) t0, 0 < T * t / r := fun t ht => by
    have := ht.1; positivity
  rcases le_or_gt 3 β with h3 | h3
  · refine hred' (β / 2 + 1 / 8) (1 / 2 / n) (by positivity) (by positivity) (fun t ht => ?_) ?_
    · refine (Qf_le_big h (hTt t ht)).trans (le_of_eq ?_)
      rw [← hβ, div_pow (T * t), hr2]; ring
    · have h1 := finE_big hfin h3 hw
      have hH4 : 16 ≤ H ^ 2 := by
        have : 4 ≤ H := by rw [hH]; linarith only [h3]
        have := mul_self_le_mul_self (by norm_num) this; linarith only [this, sq H]
      have h2 : 1 / 2 / (n : ℝ) * z2r ≤ w / 32 := by
        have h4 : w / H ^ 2 ≤ w / 16 := div_le_div_of_nonneg_left hw0 (by norm_num) hH4
        have h5 : 1 / 2 / (n : ℝ) * z2r = 1 / 2 * (1 / (n : ℝ) * z2r) := by ring
        rw [h5]; linarith only [hninv, h4]
      linarith only [h1, h2]
  · obtain ⟨hX, hq⟩ := finE_mid hfin (he2 h3) hb (heb h3) hw
    obtain ⟨X, hXd⟩ : ∃ X, X = 4395 / 10000 * β - (β + 1) * ((A : ℝ) / S0) := ⟨_, rfl⟩
    rw [← hXd] at hX hq
    have hρ : 0 < X / z0r := div_pos hX hz0p
    have hW0p : 0 ≤ W0 β := by
      unfold W0; have := mul_nonneg (by linarith only [hb] : 0 ≤ β - 1) (by
          linarith only [hb] : 0 ≤ β + 7 / 4)
      positivity
    have hW2p : 0 ≤ W2 β := by
      unfold W2; have := mul_nonneg (by linarith only [hb] : 0 ≤ β - 1) (by
          linarith only [hb] : 0 ≤ β + 7 / 4)
      positivity
    have hWw : W2 β / n * z2r ≤ (1 / 36 + 131 / 1000 * (β - 1)) * w := by
      have h1 := W2_le hb
      rw [← hH] at h1
      calc W2 β / n * z2r = W2 β * (1 / (n : ℝ) * z2r) := by ring
        _ ≤ W2 β * (w / H ^ 2) := by gcongr
        _ ≤ (H ^ 2 * (1 / 36 + 131 / 1000 * (β - 1))) * (w / H ^ 2) := by gcongr
        _ = _ := by field_simp
    have hmain : z0r * (W0 β * z0r + W2 β / n * z2r) ≤ X ^ 2 := by
      refine le_trans ?_ hq
      gcongr
    have hcl := close_ineq hz0p hX hmain
    refine hred' ((X / z0r + W0 β / (X / z0r)) / 2) (W2 β / n / (2 * (X / z0r))) (by positivity)
      (by positivity) (fun t ht => ?_) ?_
    · have hs2 := hs3 h3 t ht
      refine (Qf_le_mid hkc h (hTt t ht) hs2 hρ).trans (le_of_eq ?_)
      rw [← hβ, div_pow (T * t), hr2]; field_simp
    · rw [hXd] at hcl ⊢; rw [hH]; linarith only [hcl]

end

/-! ### Cells for large `n` -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- exponential modulus bound on a row with vanishing constant -/
private lemma mvE_ub {N : ℕ} {ws : List Row} (hW : RowsOK N ws) (h0 : ∀ i < N, (rw' ws i).2.1 = 0)
    (h : IsStandardizedLaw μ) {i m num den : ℕ} (hi : i < N) {t : ℝ}
    (ht : t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N))
    (hnd : (num : ℝ) / den ≤ m / (thirdMoment μ + 1) ^ 2) (s : ℕ) :
    ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ m ≤ (mvE num den s (rw' ws i) : ℕ) / S0 := by
  have hS := S0R_pos
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  have h1 := hW.m i hi μ h t ht.1.le ht.2.le
  rw [h0 i hi, Nat.cast_zero, zero_div, add_zero] at h1
  set H := thirdMoment μ + 1 with hH
  have hH0 : 0 < H := by rw [hH]; linarith
  set V := ((rw' ws i).2.2.1 : ℝ) / S0 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  set f := ‖charFun μ (123 / 20 * t / H)‖ with hf
  have hf0 : 0 ≤ f := norm_nonneg _
  have h2 : f ≤ exp (-(V / H ^ 2)) := by
    refine abs_le_of_sq_le_sq' ?_ (exp_pos _).le |>.2
    have h3 : exp (-(V / H ^ 2)) ^ 2 = exp (-(2 / H ^ 2 * V)) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [h3]
    refine h1.trans ?_
    have := add_one_le_exp (-(2 / H ^ 2 * V)); linarith
  have h4 : f ^ m ≤ exp (-(m / H ^ 2 * V)) := by
    refine (pow_le_pow_left₀ hf0 h2 m).trans (le_of_eq ?_)
    rw [← exp_nat_mul]; congr 1; ring
  refine h4.trans ?_
  unfold mvE
  refine expU_ub ?_
  have e : Nat.div (Nat.mul num (rw' ws i).2.2.1) den = num * (rw' ws i).2.2.1 / den := rfl
  rw [e]
  calc ((num * (rw' ws i).2.2.1 / den : ℕ) : ℝ) / S0 ≤ (num * (rw' ws i).2.2.1 / den : ℝ) / S0 := by
        have := floor_le (num * (rw' ws i).2.2.1) den
        push_cast at this; gcongr
    _ = num / den * V := by rw [hV]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnd hV0

set_option maxHeartbeats 1000000 in
-- The proof unfolds the whole evaluator and tracks some thirty named integer quantities.
/-- **Soundness of a cell of the large-`n` family.** -/
private lemma cellE_sound (hkc : RealPart) {ws : List Row} (hW : RowsOK 800 ws)
    (h0 : ∀ i < 800, (rw' ws i).2.1 = 0) (h : IsStandardizedLaw μ) (n : ℕ+) (hn : 22 ≤ n.1)
    {al ah k : ℕ} (hal : 0 < al) (hc : cellE ws al ah k = true) (hk390 : 8530 ≤ al ∨ k ≤ 390)
    (ha1 : (al : ℝ) / 10000 ≤ (thirdMoment μ + 1) / √(n.1 : ℝ))
    (ha2 : (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ (ah : ℝ) / 10000) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      4395 / 10000 * thirdMoment μ / √(n.1 : ℝ) := by
  have hS := S0R_pos
  have hS0 := S0_pos
  have hSe : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  set β := thirdMoment μ with hβ
  have hn22 : (22 : ℝ) ≤ n.1 := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n.1 := by linarith
  obtain ⟨r, hrd⟩ : ∃ r, r = √(n.1 : ℝ) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 hn'
  have hr2 : r ^ 2 = n.1 := by rw [hrd]; exact Real.sq_sqrt hn'.le
  rw [← hrd] at ha1 ha2 ⊢
  -- unfold the checker
  unfold cellE at hc
  simp only [force_eq] at hc
  rw [runA_eq] at hc
  obtain ⟨zh, hzh⟩ : ∃ z, z = 1512900000000 * S0 / (512000000 * (ah * ah)) := ⟨_, rfl⟩
  obtain ⟨zl, hzl⟩ : ∃ z, z = 1512900000000 * S0 / (512000000 * (al * al)) := ⟨_, rfl⟩
  rw [← hzh, ← hzl] at hc
  obtain ⟨P, hPd⟩ : ∃ P : Par, P = ⟨ex zh, ex zl, mu (ex zh) (ex zh), mu (ex zl) (ex zl),
    1860867000000000000, 12288000000000 * al ^ 3, 2815305684300000000000000000000,
    5242880000000000000000 * al ^ 5⟩ := ⟨_, rfl⟩
  rw [← hPd] at hc
  obtain ⟨t, htd⟩ : ∃ t, t = stA nxE (mvE 2100000000 (22 * (ah * ah))) P (ws.take k) S0 k :=
      ⟨_, rfl⟩
  rw [← htd] at hc
  obtain ⟨S3, hS3⟩ : ∃ q, q = loopB nxE (mvE 100000000 (ah * ah)) (ws.drop k) 0 0 := ⟨_, rfl⟩
  obtain ⟨er, her⟩ : ∃ q, q = 1512900000000 * (k * S0) / (2457600000000 * (al * al)) := ⟨_, rfl⟩
  obtain ⟨tl, htl⟩ : ∃ q, q = tlU t.g (1512900000000 * (k * k)) (512000000 * (ah * ah)) := ⟨_, rfl⟩
  rw [← hS3, ← her, ← htl] at hc
  obtain ⟨tot, htot⟩ : ∃ q, q = (t.P2 / 2 + 1 + S3) / 800 + 1 + (er + 1) + tl := ⟨_, rfl⟩
  rw [← htot] at hc
  obtain ⟨A, hA⟩ : ∃ q, q = 10000 * tot / al + 1 := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ q, q = t.Z0 / 800 + 1 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ q, q = t.Z2 / 800 + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ q, q = 4690 * al / 1000 - 20000 := ⟨_, rfl⟩
  rw [← hA, ← hz0, ← hz2, ← he] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hfin, c4⟩, c5⟩ := hc
  have c4 := Nat.le_of_ble_eq_true c4
  have c5 := Nat.le_of_ble_eq_true c5
  -- real parameters
  set H := β + 1 with hH
  have hH0 : 0 < H := by rw [hH]; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = H / r := ⟨_, rfl⟩
  rw [← ha] at ha1 ha2
  have ha0 : 0 < a := by rw [ha]; positivity
  have hHa : H = a * r := by rw [ha]; field_simp
  have hal0 : (0 : ℝ) < al := by exact_mod_cast hal
  have hah0 : (0 : ℝ) < ah := by
    have := ha0.trans_le ha2; by_contra hcon
    have : (ah : ℝ) ≤ 0 := not_lt.1 hcon
    linarith [div_nonpos_of_nonpos_of_nonneg this (by norm_num : (0 : ℝ) ≤ 10000)]
  have hah : 0 < ah := by exact_mod_cast hah0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast c4
  obtain ⟨T, hT⟩ : ∃ T, T = 123 / 20 * r / H := ⟨_, rfl⟩
  have hTa : T = 123 / 20 / a := by rw [hT, ha]; field_simp
  obtain ⟨Th, hTh⟩ : ∃ T, T = 123 / 20 / ((ah : ℝ) / 10000) := ⟨_, rfl⟩
  obtain ⟨Tl, hTl⟩ : ∃ T, T = 123 / 20 / ((al : ℝ) / 10000) := ⟨_, rfl⟩
  have hTh0 : 0 < Th := by rw [hTh]; positivity
  have hThT : Th ≤ T := by rw [hTa, hTh]; gcongr
  have hTTl : T ≤ Tl := by rw [hTa, hTl]; gcongr
  have hT0 : 0 < T := hTh0.trans_le hThT
  have hTl0 : 0 < Tl := hT0.trans_le hTTl
  have hP : ParOK P (Th ^ 2 / (2 * ((800 : ℕ) : ℝ) ^ 2)) (Tl ^ 2 / (2 * ((800 : ℕ) : ℝ) ^ 2))
      (T ^ 3 / (3 * ((800 : ℕ) : ℝ) ^ 3)) (T ^ 5 / (5 * ((800 : ℕ) : ℝ) ^ 5)) := by
    rw [hPd]
    refine parOK_of ?_ ?_ ?_ ?_ (by positivity) (by positivity)
    · rw [hzh]; refine floor_scaled ?_
      rw [hTh]; push_cast; field_simp; norm_num
    · rw [hzl]; refine floor_scaled ?_
      rw [hTl]; push_cast; field_simp; norm_num
    · have h1 : T ^ 3 ≤ Tl ^ 3 := pow_le_pow_left₀ hT0.le hTTl 3
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 * ((800 : ℕ) : ℝ) ^ 3)
      refine h2.trans (le_of_eq ?_)
      rw [hTl]; push_cast; field_simp; norm_num
    · have h1 : T ^ 5 ≤ Tl ^ 5 := pow_le_pow_left₀ hT0.le hTTl 5
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 5 * ((800 : ℕ) : ℝ) ^ 5)
      refine h2.trans (le_of_eq ?_)
      rw [hTl]; push_cast; field_simp; norm_num
  have harg : ∀ t : ℝ, T * t / r = 123 / 20 * t / (thirdMoment μ + 1) := fun t => by
    rw [hT, ← hβ, ← hH]; field_simp
  have hasq : a ^ 2 ≤ ((ah : ℝ) / 10000) ^ 2 := pow_le_pow_left₀ ha0.le ha2 2
  have hHn : H ^ 2 = a ^ 2 * n.1 := by rw [hHa, mul_pow, hr2]
  have hexp1 : ((2100000000 : ℕ) : ℝ) / ((22 * (ah * ah) : ℕ) : ℝ) ≤
      ((n.1 - 1 : ℕ) : ℝ) / (thirdMoment μ + 1) ^ 2 := by
    rw [← hβ, ← hH, hHn, Nat.cast_sub (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h1 : a ^ 2 * 100000000 ≤ (ah : ℝ) * ah := by
      rw [div_pow, le_div_iff₀ (by norm_num)] at hasq; linarith only [hasq]
    have h2 : 21 * (n.1 : ℝ) ≤ 22 * (n.1 - 1) := by linarith only [hn22]
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [h3]
  have hexp2 : ((100000000 : ℕ) : ℝ) / ((ah * ah : ℕ) : ℝ) ≤ (n.1 : ℝ) / (thirdMoment μ + 1) ^ 2 :=
      by
    rw [← hβ, ← hH, hHn, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h1 : a ^ 2 * 100000000 ≤ (ah : ℝ) * ah := by
      rw [div_pow, le_div_iff₀ (by norm_num)] at hasq; linarith only [hasq]
    have h3 := mul_le_mul_of_nonneg_right h1 hn'.le
    linarith only [h3]
  -- scaled outputs
  have hz0' : (t.Z0 : ℝ) / S0 / ((800 : ℕ) : ℝ) ≤ (z0 : ℝ) / S0 := by
    have := div_lt_succ t.Z0 (b := 800) (by norm_num)
    rw [hz0]; push_cast at this ⊢
    rw [div_right_comm]; gcongr
  have hz2' : (t.Z2 : ℝ) / S0 / ((800 : ℕ) : ℝ) ≤ (z2 : ℝ) / S0 := by
    have := div_lt_succ t.Z2 (b := 800) (by norm_num)
    rw [hz2]; push_cast at this ⊢
    rw [div_right_comm]; gcongr
  have hal47 : (al : ℝ) / 10000 * (469 / 100) ≤ H := by
    rw [hHa]
    refine mul_le_mul ha1 ?_ (by norm_num) ha0.le
    refine abs_le_of_sq_le_sq' ?_ hr.le |>.2
    rw [hr2]; norm_num; linarith only [hn22]
  have hal2 : β < 3 → al < 8529 := fun h3 => by
    have : (al : ℝ) < 8529 := by rw [hH] at hal47; linarith only [hal47, h3]
    exact_mod_cast this
  refine close_family hkc h (n := n.1) hr hr2 hfin (by rw [hz0]; omega) (by
      rw [← hβ, ← hH, ← ha]; exact ha2)
    (fun h3 => by have := hal2 h3; rw [he]; omega) (fun h3 => ?_) (T := T)
    (t0 := (k : ℝ) / ((800 : ℕ) : ℝ)) hT0 (fun h3 t ht => ?_) (fun α γ hα hγ hwb => ?_)
  · rw [div_le_iff₀ (by norm_num), he]
    refine sub_cast_le (by nlinarith only [hb]) ?_
    have := floor_le (4690 * al) 1000
    push_cast at this ⊢
    rw [hH] at hal47
    linarith only [this, hal47]
  · have hk3 : k ≤ 390 := by have := hal2 h3; rcases hk390 with hk | hk <;> omega
    rw [harg, div_le_iff₀ (by rw [← hβ, ← hH]; exact hH0), ← hβ, ← hH]
    have h1 := ht.2.le
    have h2 : (k : ℝ) ≤ 390 := by exact_mod_cast hk3
    push_cast at h1
    have h3 : (2 : ℝ) ≤ H := by rw [hH]; linarith only [hb]
    have h4 : (k : ℝ) / 800 ≤ 390 / 800 := by gcongr
    linarith only [h1, h3, h4]
  · rw [← hβ, ← hH, ← ha]
    have hM := run_sound hW (by norm_num) c4 (by omega) h n (r := r) (T := T) (Th := Th) (Tl := Tl)
      hrd hTh0 hThT hTTl hα hγ hwb hP le_rfl le_rfl
      (fun i hi t ht => by
        rw [harg]
        have := mvE_ub hW h0 h (m := n.1 - 1) (i := i) (by omega) ht hexp1
          (stA nxE (mvE 2100000000 (22 * (ah * ah))) P (ws.take k) S0 (i + 1)).s
        unfold mA; rw [rw'_take hi]; exact this)
      (fun j => if j = 0 then t.s else 0) (by rw [htd]; simp) (fun i _ => by simp [nxE])
      (qv := mvE 100000000 (ah * ah))
      (fun i hi t' ht => by
        rw [harg]
        exact mvE_ub hW h0 h (m := n.1) (i := k + i) (by omega) ht hexp2 _) x
    simp only at hM
    have hS3' : loopB nxE (mvE 100000000 (ah * ah)) (ws.drop k) t.s 0 = S3 := by
      rw [hS3]
      cases hq : ws.drop k with
      | nil => rfl
      | cons w' ws' => simp only [loopB, force_eq]; rfl
    rw [← htd, hS3'] at hM
    refine hM.trans ?_
    have hg3 : (k : ℝ) * Tl ^ 2 / (12 * ((800 : ℕ) : ℝ) ^ 3) ≤ ((er + 1 : ℕ) : ℝ) / S0 := by
      rw [her]; refine ceil_scaled (by positivity) (le_of_eq ?_)
      rw [hTl]; push_cast; field_simp; norm_num
    have htlr : 1 / π * (exp (-(Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) *
        rT ((Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) / 2) ≤ (tl : ℝ) / S0 := by
      rw [htl]
      refine tlU_ub (by positivity) (by positivity) ?_ (exp_pos _).le ?_
      · rw [hTh]; push_cast; field_simp; norm_num
      · have := (invA (nx := nxE) (mv := mvE 2100000000 (22 * (ah * ah))) (ws := ws.take k) (s0 :=
            S0)
          hP k (by rw [List.length_take, hW.len]; omega)).hg
        rw [← htd] at this
        refine le_trans (le_of_eq ?_) this
        congr 1; push_cast; field_simp
    have htotr := tot_ub (P2 := t.P2) (S3 := S3) (N := 800) (by norm_num) hg3 htlr
    rw [← htot] at htotr
    have hTr : Tl / T = a / ((al : ℝ) / 10000) := by rw [hTl, hTa]; field_simp
    have hTr1 : 1 ≤ Tl / T := by rw [le_div_iff₀ hT0]; linarith
    have hS3p : 0 ≤ (S3 : ℝ) / S0 / ((800 : ℕ) : ℝ) := by positivity
    have hTLp : 0 ≤ 1 / π * (exp (-(Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) *
        rT ((Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) / 2) := by
      have : 0 ≤ rT ((Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) := by unfold rT; positivity
      positivity
    have hrest := mul_le_mul_of_nonneg_left htotr (by linarith : 0 ≤ Tl / T)
    have hAle : a * ((tot : ℝ) / S0 / ((al : ℝ) / 10000)) ≤ a * ((A : ℝ) / S0) := by
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      rw [hA]; refine ceil_scaled hal (le_of_eq ?_)
      push_cast; field_simp
    have hf1 : 1 / r * (α * ((t.Z0 : ℝ) / S0 / ((800 : ℕ) : ℝ)) +
        γ * ((t.Z2 : ℝ) / S0 / ((800 : ℕ) : ℝ))) ≤
        1 / r * (α * ((z0 : ℝ) / S0) + γ * ((z2 : ℝ) / S0)) := by gcongr
    have h9 := mul_le_mul_of_nonneg_right hTr1 (add_nonneg hS3p hTLp)
    rw [one_mul] at h9
    rw [add_assoc _ ((S3 : ℝ) / S0 / ((800 : ℕ) : ℝ)) _, mul_add] at hrest
    have h10 : Tl / T * ((tot : ℝ) / S0) = a * ((tot : ℝ) / S0 / ((al : ℝ) / 10000)) := by
      rw [hTr]; ring
    linarith only [h9, hrest, hf1, h10, hAle]

end

/-! ### Decaying estimate from the origin -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- Decaying estimate of `|f(x/r)^n - e^{-x²/2}|` from the origin. -/
private lemma diff_decay (h : IsStandardizedLaw μ) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrn : r ^ 2 = n) {x m α γ : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ)
    (hmod : ∀ u ∈ Ioo 0 x, exp (u ^ 2 / 2) * ‖charFun μ (u / r)‖ ^ (n - 1) ≤ m)
    (hQ : ∀ u ∈ Ioo 0 x, ‖charFun μ (u / r) + (∫ y : ℝ, (y * Complex.I) *
        Complex.exp ((u / r : ℝ) * y * Complex.I) ∂μ) / (u / r : ℝ)‖ ≤ (u / r) * (α + γ * u ^ 2)) :
    ‖charFun μ (x / r) ^ n - Complex.ofReal (exp (-x ^ 2 / 2))‖ ≤
      exp (-x ^ 2 / 2) * (m / r * (α * x ^ 3 / 3 + γ * x ^ 5 / 5)) := by
  have hE : ∀ z : ℝ, exp (z ^ 2 / 2) * exp (-z ^ 2 / 2) = 1 := fun z => by
    rw [← exp_add]; simp; ring_nf
  have key : ∀ z : ℝ, ‖charFun μ (z / r) ^ n - Complex.ofReal (exp (-z ^ 2 / 2))‖ =
      exp (-z ^ 2 / 2) * ‖Psi μ n r z - 1‖ := fun z => by
    have e : charFun μ (z / r) ^ n - Complex.ofReal (exp (-z ^ 2 / 2)) =
        Complex.ofReal (exp (-z ^ 2 / 2)) * (Psi μ n r z - 1) := by
      unfold Psi
      have := hE z
      have h2 : (Complex.ofReal (exp (-z ^ 2 / 2))) * Complex.ofReal (exp (z ^ 2 / 2)) = 1 := by
        rw [← Complex.ofReal_mul, mul_comm, this, Complex.ofReal_one]
      linear_combination (-charFun μ (z / r) ^ n) * h2
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hP0 := h.probability
  have hPsi0 : Psi μ n r 0 = 1 := by unfold Psi; simp
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  have hcont : Continuous (Psi μ n r) := by
    unfold Psi
    have hP := h.probability
    have : Continuous (charFun μ) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_charFun_std h s).continuousAt
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul ((this.comp (by fun_prop)).pow n)
  -- estimate of the increment
  have hinc : ‖Psi μ n r x - Psi μ n r 0‖ ≤ m / r * (α * x ^ 3 / 3 + γ * x ^ 5 / 5) := by
    have hB : ∀ u : ℝ, HasDerivAt (fun u => m / r * (α * u ^ 3 / 3 + γ * u ^ 5 / 5))
        (m / r * (α * u ^ 2 + γ * u ^ 4)) u := fun u => by
      refine ((((hasDerivAt_pow 3 u).const_mul α).div_const 3).add
        (((hasDerivAt_pow 5 u).const_mul γ).div_const 5)).const_mul (m / r) |>.congr_deriv ?_
      push_cast; ring
    -- work on `[p', x]` and let `p' → 0`
    have hstep : ∀ p' ∈ Ioo 0 x, ‖Psi μ n r x - Psi μ n r p'‖ ≤
        m / r * (α * x ^ 3 / 3 + γ * x ^ 5 / 5) := fun p' hp' => by
      have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := p') (b := x)
        (f := fun u => Psi μ n r u - Psi μ n r p')
        (f' := fun u => Complex.ofReal (exp (u ^ 2 / 2) * u) * charFun μ (u / r) ^ (n - 1) *
          (charFun μ (u / r) + (∫ y : ℝ, (y * Complex.I) *
            Complex.exp ((u / r : ℝ) * y * Complex.I) ∂μ) / (u / r : ℝ)))
        (hcont.sub continuous_const).continuousOn
        (fun u hu => ((hasDerivAt_Psi h hn hr hrn (hp'.1.trans_le hu.1)).sub_const
          _).hasDerivWithinAt)
        (B := fun u => m / r * (α * u ^ 3 / 3 + γ * u ^ 5 / 5))
        (B' := fun u => m / r * (α * u ^ 2 + γ * u ^ 4))
        (by
          rw [sub_self, norm_zero]
          have := hp'.1
          positivity)
        hB (fun u hu => by
          have hu0 : 0 < u := hp'.1.trans_le hu.1
          have hmem : u ∈ Ioo 0 x := ⟨hp'.1.trans_le hu.1, hu.2⟩
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (mul_pos (exp_pos _) hu0)]
          have h2 := mul_le_mul (hmod u hmem) (hQ u hmem) (norm_nonneg _) hm
          have h3 := mul_le_mul_of_nonneg_left h2 hu0.le
          refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
          · ring
          · field_simp)
      exact h1 (right_mem_Icc.2 hp'.2.le)
    have hlim : Filter.Tendsto (fun p' => ‖Psi μ n r x - Psi μ n r p'‖) (nhdsWithin 0 (Ioi 0))
        (nhds ‖Psi μ n r x - Psi μ n r 0‖) :=
      ((continuous_const.sub hcont).norm.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with p' hp' using hstep p' hp'
  rw [key]
  rw [hPsi0] at hinc
  exact mul_le_mul_of_nonneg_left hinc (exp_pos _).le

end

/-! ### Gaussian moments -/

section
open Real Set MeasureTheory

private lemma moment_int {b : ℝ} (hb : 0 < b) (q : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ q * exp (-b * x ^ 2) =
      b ^ (-((q : ℝ) + 1) / 2) * (1 / 2) * Gamma (((q : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := b) two_pos
    (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith) hb
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [rpow_natCast, rpow_ofNat]

private lemma integrableOn_moment {b : ℝ} (hb : 0 < b) (q : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ q * exp (-b * x ^ 2)) (Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := q)
    (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith)).integrableOn (s := Ioi 0)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast]

private lemma M2_le : ∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(7 / 16) * x ^ 2) ≤ 15315 / 10000 := by
  rw [moment_int (by norm_num) 2]
  have hG : Gamma (((2 : ℕ) + 1 : ℝ) / 2) = √π / 2 := by
    have := Real.Gamma_nat_add_half 1
    norm_num at this ⊢; rw [← this]
  rw [hG]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (7 / 16 : ℝ) ^ (-(((2 : ℕ) : ℝ) + 1) / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc2 : c ^ 2 = 4096 / 343 := by
    rw [hc, ← rpow_natCast, ← rpow_mul (by norm_num)]
    have : -(((2 : ℕ) : ℝ) + 1) / 2 * ((2 : ℕ) : ℝ) = ((-3 : ℤ) : ℝ) := by push_cast; norm_num
    rw [this, rpow_intCast]; norm_num
  rw [← hc]
  have hp := pi_lt_d4
  have h2 : (c * (1 / 2) * (√π / 2)) ^ 2 ≤ (15315 / 10000) ^ 2 := by
    have : (c * (1 / 2) * (√π / 2)) ^ 2 = c ^ 2 * √π ^ 2 / 16 := by ring
    rw [this, hc2, Real.sq_sqrt pi_pos.le]; linarith
  exact abs_le_of_sq_le_sq' h2 (by norm_num) |>.2

private lemma M4_le : ∫ x in Ioi (0 : ℝ), x ^ 4 * exp (-(7 / 16) * x ^ 2) ≤ 526 / 100 := by
  rw [moment_int (by norm_num) 4]
  have hG : Gamma (((4 : ℕ) + 1 : ℝ) / 2) = 3 * √π / 4 := by
    have := Real.Gamma_nat_add_half 2
    norm_num [Nat.doubleFactorial] at this ⊢; rw [← this]
  rw [hG]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (7 / 16 : ℝ) ^ (-(((4 : ℕ) : ℝ) + 1) / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc2 : c ^ 2 = 1048576 / 16807 := by
    rw [hc, ← rpow_natCast, ← rpow_mul (by norm_num)]
    have : -(((4 : ℕ) : ℝ) + 1) / 2 * ((2 : ℕ) : ℝ) = ((-5 : ℤ) : ℝ) := by push_cast; norm_num
    rw [this, rpow_intCast]; norm_num
  rw [← hc]
  have hp := pi_lt_d4
  have h2 : (c * (1 / 2) * (3 * √π / 4)) ^ 2 ≤ (526 / 100) ^ 2 := by
    have : (c * (1 / 2) * (3 * √π / 4)) ^ 2 = c ^ 2 * (9 * √π ^ 2) / 64 := by ring
    rw [this, hc2, Real.sq_sqrt pi_pos.le]; linarith
  exact abs_le_of_sq_le_sq' h2 (by norm_num) |>.2

/-- scaled moment integral over a finite interval -/
private lemma scaled_moment {T t0 α γ : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t0) (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    ∫ t in (0 : ℝ)..t0,
        T * (exp (-(7 / 16) * (T * t) ^ 2) * (α * (T * t) ^ 2 / 3 + γ * (T * t) ^ 4 / 5)) ≤
      α * (15315 / 30000) + γ * (526 / 500) := by
  set F : ℝ → ℝ := fun x => exp (-(7 / 16) * x ^ 2) * (α * x ^ 2 / 3 + γ * x ^ 4 / 5) with hF
  have hFi : IntegrableOn F (Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ => α / 3 * (x ^ 2 * exp (-(7 / 16) * x ^ 2)) +
        γ / 5 * (x ^ 4 * exp (-(7 / 16) * x ^ 2))) (Ioi 0) :=
      ((integrableOn_moment (b := 7 / 16) (by norm_num) 2).const_mul (α / 3)).add
        ((integrableOn_moment (b := 7 / 16) (by norm_num) 4).const_mul (γ / 5))
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hF]; ring
  have hF0 : ∀ x, 0 ≤ F x := fun x => by rw [hF]; positivity
  have e1 : ∫ t in (0 : ℝ)..t0, T * F (T * t) = ∫ x in (0 : ℝ)..T * t0, F x := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x =>
        F x) hT.ne']
    rw [mul_zero, smul_eq_mul]; field_simp
  rw [e1, intervalIntegral.integral_of_le (by positivity)]
  have h2 : ∫ x in Ioc 0 (T * t0), F x ≤ ∫ x in Ioi 0, F x :=
    setIntegral_mono_set hFi (ae_of_all _ hF0) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  refine h2.trans ?_
  have e2 : ∫ x in Ioi (0 : ℝ), F x =
      α / 3 * (∫ x in Ioi (0 : ℝ), x ^ 2 * exp (-(7 / 16) * x ^ 2)) +
      γ / 5 * ∫ x in Ioi (0 : ℝ), x ^ 4 * exp (-(7 / 16) * x ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrableOn_moment (by norm_num) 2).const_mul _) ((integrableOn_moment (by
          norm_num) 4).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hF]; ring
  rw [e2]
  have a1 := mul_le_mul_of_nonneg_left M2_le (by positivity : 0 ≤ α / 3)
  have a2 := mul_le_mul_of_nonneg_left M4_le (by positivity : 0 ≤ γ / 5)
  linarith

/-- the full Gaussian integral over a finite interval -/
private lemma gauss_total {T t0 : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t0) :
    ∫ t in (0 : ℝ)..t0, exp (-(T * t) ^ 2 / 2) ≤ 125332 / 100000 / T := by
  have e0 : ∀ t : ℝ, exp (-(T * t) ^ 2 / 2) = exp (-(T ^ 2 / 2) * t ^ 2) := fun t => by
    congr 1; ring
  simp_rw [e0]
  have hb : 0 < T ^ 2 / 2 := by positivity
  rw [intervalIntegral.integral_of_le ht0]
  have hi : IntegrableOn (fun t : ℝ => exp (-(T ^ 2 / 2) * t ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  refine (setIntegral_mono_set hi (ae_of_all _ fun t => (exp_pos _).le)
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self)).trans ?_
  rw [integral_gaussian_Ioi]
  have h1 : √(π / (T ^ 2 / 2)) = √(2 * π) / T := by
    rw [show π / (T ^ 2 / 2) = 2 * π / T ^ 2 by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_sq hT.le]
  have h2 : √(2 * π) ≤ 250664 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]; have := pi_lt_d6; norm_num at *; linarith
  rw [h1, div_div, div_le_div_iff₀ (by positivity) hT]
  nlinarith

end

/-! ### Estimates for small scales -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

private lemma k1_le_tenth {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 10) : k1 t ≤ 105 / 100 / (π * t) := by
  have h2 := cK_le h0 (by linarith : t < 1)
  have h3 := cK_nonneg h0 (by linarith : t < 1)
  have hp : 0 < π * t := by positivity
  have hp1 : π * t ≤ 31416 / 100000 := by have := pi_lt_d4; nlinarith [pi_pos]
  unfold k1
  rw [Real.sqrt_le_left (by positivity)]
  have h4 : cK t ^ 2 ≤ (1 / (π * t)) ^ 2 := by nlinarith
  have h5 : 1 ≤ 987 / 10000 * (1 / (π * t)) ^ 2 := by
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
  have e : (105 / 100 / (π * t)) ^ 2 = (105 / 100) ^ 2 * (1 / (π * t)) ^ 2 := by
    rw [div_pow, one_div_pow]; ring
  rw [e]; nlinarith

/-- monotonicity in the scale of a remote exponential -/
private lemma exp_scale {V a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hV : b ^ 2 / 2 ≤ V) :
    exp (-(V / a ^ 2)) ≤ a / b * exp (-(V / b ^ 2)) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : b / a ≤ exp (V / b ^ 2 * ((b / a) ^ 2 - 1)) := by
    set u := b / a with hu
    have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ha]; linarith
    have h2 : (1 : ℝ) / 2 ≤ V / b ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : u - 1 ≤ V / b ^ 2 * (u ^ 2 - 1) := by
      have h4 : 0 ≤ u ^ 2 - 1 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h2 h4
      nlinarith
    have := add_one_le_exp (V / b ^ 2 * (u ^ 2 - 1)); linarith
  have h2 : exp (-(V / b ^ 2)) = exp (-(V / a ^ 2)) * exp (V / b ^ 2 * ((b / a) ^ 2 - 1)) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a / b * exp (-(V / a ^ 2)))
  have e : a / b * exp (-(V / a ^ 2)) * (b / a) = exp (-(V / a ^ 2)) := by field_simp
  rw [e] at h3; linarith

/-- the tail term is negligible for small `a` -/
private lemma tail_small {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) :
    1 / π * (exp (-(123 / 20 / a * (1 / 10)) ^ 2 / 2) *
        rT ((123 / 20 / a * (1 / 10)) ^ 2 / 2) / 2) ≤
      a * (2 / 100000) := by
  obtain ⟨z, hz⟩ : ∃ z, z = (123 / 20 / a * (1 / 10)) ^ 2 / 2 := ⟨_, rfl⟩
  have hz' : z = 15129 / 80000 / a ^ 2 := by rw [hz]; field_simp; norm_num
  have hz0 : 0 < z := by rw [hz']; positivity
  have ha2 : a ^ 2 ≤ 1 / 100 := by nlinarith
  have hz1 : 18 ≤ z := by
    rw [hz', le_div_iff₀ (by positivity)]; nlinarith
  have e1 : -(123 / 20 / a * (1 / 10)) ^ 2 / 2 = -z := by rw [hz]; ring
  rw [e1, ← hz]
  have hr : rT z ≤ 1 / z := by
    unfold rT
    rw [div_le_div_iff₀ (by positivity) hz0]; nlinarith [sq_nonneg z]
  have hr0 : 0 ≤ rT z := by unfold rT; positivity
  have hexp : exp (-z) ≤ 24 / z ^ 4 := by
    have h1 := Real.pow_div_factorial_le_exp z hz0.le 4
    have h2 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h2] at h1
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    rw [div_le_iff₀ (by norm_num)] at h1; linarith
  have hpi : 1 / π ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) pi_gt_three.le
  have h3 : 1 / π * (exp (-z) * rT z / 2) ≤ 1 / 3 * (24 / z ^ 4 * (1 / z) / 2) := by gcongr
  refine h3.trans ?_
  have h4 : 1 / 3 * (24 / z ^ 4 * (1 / z) / 2) = 4 / z ^ 5 := by field_simp; norm_num
  rw [h4, div_le_iff₀ (by positivity), hz']
  have h5 : a * (2 / 100000) * (15129 / 80000 / a ^ 2) ^ 5 =
      2 / 100000 * (15129 / 80000) ^ 5 / a ^ 9 := by
    field_simp
  rw [h5, le_div_iff₀ (by positivity)]
  have h6 : a ^ 9 ≤ (1 / 10) ^ 9 := pow_le_pow_left₀ ha.le ha1 9
  calc 4 * a ^ 9 ≤ 4 * (1 / 10) ^ 9 := by gcongr
    _ ≤ _ := by norm_num

/-- modulus bound near the origin with exponential weight -/
private lemma weighted_modulus
    (hκ : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - 1 / 2 * y ^ 2 + 992 / 10000 * y ^ 3)
    (h : IsStandardizedLaw μ) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = n)
    (ha1 : (thirdMoment μ + 1) / r ≤ 1 / 10) {u x : ℝ} (hu : 0 < u) (hux : u ≤ x)
    (hx : (thirdMoment μ + 1) / r * x ≤ 123 / 200) :
    exp (u ^ 2 / 2) * ‖charFun μ (u / r)‖ ^ (n - 1) ≤ exp (x ^ 2 / 16) := by
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set H := thirdMoment μ + 1 with hH
  have hH2 : 2 ≤ H := by rw [hH]; linarith
  set s := u / r with hs
  have hs0 : 0 < s := by positivity
  have h1 := normSq_charFun_le h (a := 1 / 2) (b := 992 / 10000) (c := 0) (by norm_num)
    (fun y hy => by have := hκ y hy; linarith) hs0.le
  rw [← hH] at h1
  set E := s ^ 2 - 2 * (992 / 10000) * H * s ^ 3 with hE
  have h2 : ‖charFun μ s‖ ≤ exp (-(E / 2)) := by
    refine abs_le_of_sq_le_sq' ?_ (exp_pos _).le |>.2
    have h3 : exp (-(E / 2)) ^ 2 = exp (-E) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [h3]
    refine h1.trans ?_
    have := add_one_le_exp (-E); rw [hE] at this ⊢; linarith
  have h4 : ‖charFun μ s‖ ^ (n - 1) ≤ exp (-((n - 1) * (E / 2))) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans (le_of_eq ?_)
    rw [← exp_nat_mul, Nat.cast_sub hn]; congr 1; push_cast; ring
  refine (mul_le_mul_of_nonneg_left h4 (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.2
  have hus : u = s * r := by rw [hs]; field_simp
  have hu2 : u ^ 2 = s ^ 2 * n := by rw [hus, mul_pow, hr2]
  have hHs : 0 < H * s ^ 3 := by positivity
  -- `r ≥ 20`
  have hr20 : 20 ≤ r := by
    rw [div_le_iff₀ hr] at ha1; linarith
  have hs2 : s ^ 2 ≤ u ^ 2 / 400 := by
    rw [hs, div_pow, div_le_div_iff_of_pos_left (by positivity) (by positivity) (by norm_num)]
    nlinarith
  have hcub : n * (H * s ^ 3) ≤ 123 / 200 * u ^ 2 := by
    have e : (n : ℝ) * (H * s ^ 3) = H / r * u * u ^ 2 := by rw [hs, ← hr2]; field_simp
    rw [e]
    have h5 : H / r * u ≤ 123 / 200 := (mul_le_mul_of_nonneg_left hux (by positivity)).trans hx
    exact mul_le_mul_of_nonneg_right h5 (sq_nonneg u)
  have hxu : u ^ 2 / 16 ≤ x ^ 2 / 16 := by gcongr
  have e2 : u ^ 2 / 2 + -((n - 1) * (E / 2)) = s ^ 2 / 2 + 992 / 10000 * (n * (H * s ^ 3)) -
      992 / 10000 * (H * s ^ 3) := by rw [hE, hu2]; ring
  rw [e2]
  have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

end

/-! ### The range of small scales -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

set_option maxHeartbeats 1000000 in
-- The proof unfolds the whole evaluator and tracks some thirty named integer quantities.
/-- **The range `(β₃ + 1)/√n ≤ 1/10`.** -/
private lemma small_scale (hkc : RealPart)
    (hκ : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - 1 / 2 * y ^ 2 + 992 / 10000 * y ^ 3)
    {ws : List Row} (hW : RowsOK 800 ws) (h0 : ∀ i < 800, (rw' ws i).2.1 = 0)
    (hV : ∀ i, 80 ≤ i → i < 800 → 5000000000 ≤ (rw' ws i).2.2.1)
    (hS3 : loopB nxE (mvE 100000000 1000000) (ws.drop 80) 0 0 ≤ 29300000000)
    (hfin : finE 204200000000 170700000000 351700000000 1000 0 = true)
    (h : IsStandardizedLaw μ) (n : ℕ+) (ha1 : (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ 1 / 10) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      4395 / 10000 * thirdMoment μ / √(n.1 : ℝ) := by
  have hS := S0R_pos
  have hSe : (S0 : ℝ) = 10 ^ 12 := S0_real
  have hP := h.probability
  have hPn := normalizedLaw_probability h n
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  have hn1 : 1 ≤ n.1 := n.2
  have hn' : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  obtain ⟨r, hrd⟩ : ∃ r, r = √(n.1 : ℝ) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 hn'
  have hr2 : r ^ 2 = n.1 := by rw [hrd]; exact Real.sq_sqrt hn'.le
  rw [← hrd] at ha1 ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = (thirdMoment μ + 1) / r := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1' : a ≤ 1 / 10 := by rw [ha]; exact ha1
  obtain ⟨T, hT⟩ : ∃ T, T = 123 / 20 / a := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hTr : T = 123 / 20 * r / (thirdMoment μ + 1) := by rw [hT, ha]; field_simp
  have harg : ∀ t : ℝ, T * t / r = 123 / 20 * t / (thirdMoment μ + 1) := fun t => by
    rw [hTr]; field_simp
  have haT : a * T = 123 / 20 := by rw [hT]; field_simp
  refine close_family hkc h (n := n.1) hr hr2 hfin (by norm_num)
    (by rw [← ha]; push_cast; linarith) (fun _ => by norm_num) (fun _ => by push_cast; linarith)
    (T := T) (t0 := 1 / 10) hT0 (fun _ t ht => ?_) (fun α γ hα hγ hwb => ?_)
  · rw [harg, div_le_iff₀ (by linarith)]; have := ht.2; linarith
  rw [← ha]
  have hcf : ∀ t, charFun (normalizedLaw μ n) (T * t) = charFun μ (T * t / r) ^ n.1 := fun t => by
    rw [hrd]
    exact BerryEsseen.VanBeek.char_sum h n _
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (cdf (normalizedLaw μ n) x - normalCDF x) ≤
      1 / r * (α * (((170700000000 : ℕ) : ℝ) / S0) + γ * (((351700000000 : ℕ) : ℝ) / S0)) +
        a * (((204200000000 : ℕ) : ℝ) / S0) := by
    intro σ hσ
    obtain ⟨f1, f2, f3, i1, i2, i3, b1, b2, b3, hbd⟩ := smoothing_sided (normalizedLaw μ n)
      (integrable_normalized h n) hT0 x (t0 := 1 / 10) (by norm_num) (by norm_num) hT0 le_rfl hσ
    rw [normalCDF, cdf_eq_real, cdf_eq_real]
    refine hbd.trans ?_
    have hsub : uIcc (0 : ℝ) (1 / 10) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by
          norm_num)
    -- first part
    have g1 : ∫ t in (0 : ℝ)..1 / 10, f1 t ≤
        105 / 100 / (π * r) * (α * (15315 / 30000) + γ * (526 / 500)) := by
      have h1 : ∫ t in (0 : ℝ)..1 / 10, f1 t ≤ ∫ t in (0 : ℝ)..1 / 10, 105 / 100 / (π * r) *
          (T * (exp (-(7 / 16) * (T * t) ^ 2) * (α * (T * t) ^ 2 / 3 + γ * (T * t) ^ 4 / 5))) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (i1.mono_set hsub)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
        have ht0 : 0 < t := ht.1
        have ht1 : t < 1 := by linarith [ht.2]
        refine (le_abs_self _).trans ((b1 t ⟨ht0, ht1⟩).trans ?_)
        rw [hcf, charFun_gauss]
        have hx0 : 0 < T * t := by positivity
        have hax : a * (T * t) ≤ 123 / 200 := by
          rw [← mul_assoc, haT]; linarith [ht.2]
        have hd := diff_decay h hn1 hr hr2 (x := T * t) (m := exp ((T * t) ^ 2 / 16)) (α := α) (γ :=
            γ)
          hx0.le (exp_pos _).le hα hγ
          (fun u hu => weighted_modulus hκ h hn1 hr hr2 (by rw [← ha]; exact ha1') hu.1 hu.2.le
            (by rw [← ha]; exact hax))
          (fun u hu => by
            have h2 : u / T ∈ Ioo (0 : ℝ) (1 / 10) := by
              refine ⟨div_pos hu.1 hT0, ?_⟩
              rw [div_lt_iff₀ hT0]
              have h3 := hu.2
              have h4 := mul_lt_mul_of_pos_left ht.2 hT0
              linarith
            have h3 := hwb _ h2
            have e : T * (u / T) = u := by field_simp
            rwa [e] at h3)
        have hk := k1_le_tenth ht0 ht.2.le
        refine (mul_le_mul hk hd (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        have hexp : exp (-(T * t) ^ 2 / 2) * exp ((T * t) ^ 2 / 16) =
            exp (-(7 / 16) * (T * t) ^ 2) := by
          rw [← exp_add]; congr 1; ring
        rw [← hexp]; field_simp
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (scaled_moment hT0 (by norm_num) hα hγ) (by positivity)
    -- second part
    have g2 : ∫ t in (0 : ℝ)..1 / 10, f2 t ≤ a * (20380 / 100000) := by
      have h1 : ∫ t in (0 : ℝ)..1 / 10, f2 t ≤ ∫ t in (0 : ℝ)..1 / 10, exp (-(T * t) ^ 2 / 2) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (i2.mono_set hsub)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
        have ht1 : t < 1 := by linarith [ht.2]
        have ht2 : t ≤ 1 / 2 := by linarith [ht.2]
        refine (le_abs_self _).trans ((b2 t ⟨ht.1, ht1⟩).trans ?_)
        exact mul_le_of_le_one_left (exp_pos _).le
          ((k2_le_pU ht.1 ht2).trans (pU_le_one ht.1.le ht2))
      refine h1.trans ((gauss_total hT0 (by norm_num)).trans ?_)
      have e : 125332 / 100000 / T = a * (125332 / 100000 * 20 / 123) := by rw [hT]; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left (by norm_num) ha0.le
    -- third part
    have g3 : ∫ t in (1 / 10 : ℝ)..1, f3 t ≤ a * (367 / 1000000) := by
      have hb3 : ∀ i : ℕ, 80 ≤ i → i < 800 →
          ∀ t ∈ Ioo ((i : ℝ) / ((800 : ℕ) : ℝ)) ((i + 1 : ℝ) / ((800 : ℕ) : ℝ)),
          f3 t ≤ ((rw' ws i).1 : ℝ) / S0 *
              (10 * a * ((mvE 100000000 1000000 0 (rw' ws i) : ℕ) / S0)) := by
        intro i hi1 hi2 t ht
        have hi1' : (80 : ℝ) ≤ i := by exact_mod_cast hi1
        have hi2' : (i : ℝ) + 1 ≤ 800 := by exact_mod_cast Nat.succ_le_of_lt hi2
        have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1.le
        have ht1 : t < 1 := by
          refine ht.2.trans_le ?_; push_cast; rw [div_le_one (by norm_num)]; exact hi2'
        refine (le_abs_self _).trans ((b3 t ⟨ht0, ht1⟩).trans ?_)
        have hk1p : 0 ≤ k1 t := Real.sqrt_nonneg _
        have h2 : k1 t ≤ ((rw' ws i).1 : ℝ) / S0 :=
          (k1_antitone (by positivity) ht.1.le ht1).trans (hW.K i (by omega) hi2)
        refine mul_le_mul h2 ?_ (norm_nonneg _) (hk1p.trans h2)
        rw [hcf, norm_pow, harg]
        -- modulus on the row
        have hm := hW.m i hi2 μ h t ht.1.le ht.2.le
        rw [h0 i hi2, Nat.cast_zero, zero_div, add_zero] at hm
        obtain ⟨V, hVd⟩ : ∃ V, V = ((rw' ws i).2.2.1 : ℝ) / S0 := ⟨_, rfl⟩
        rw [← hVd] at hm
        have hV1 : (1 / 10 : ℝ) ^ 2 / 2 ≤ V := by
          rw [hVd, le_div_iff₀ hS, hSe]
          have : ((5000000000 : ℕ) : ℝ) ≤ ((rw' ws i).2.2.1 : ℝ) := Nat.cast_le.2 (hV i hi1 hi2)
          push_cast at this; linarith
        have hHn : (thirdMoment μ + 1) ^ 2 = a ^ 2 * n.1 := by
          have e : thirdMoment μ + 1 = a * r := by rw [ha]; field_simp
          rw [e, mul_pow, hr2]
        have h3 : ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ≤
            exp (-(V / (thirdMoment μ + 1) ^ 2)) := by
          refine abs_le_of_sq_le_sq' ?_ (exp_pos _).le |>.2
          have e : exp (-(V / (thirdMoment μ + 1) ^ 2)) ^ 2 =
              exp (-(2 / (thirdMoment μ + 1) ^ 2 * V)) := by
            rw [← exp_nat_mul]; congr 1; push_cast; ring
          rw [e]; refine hm.trans ?_
          have := add_one_le_exp (-(2 / (thirdMoment μ + 1) ^ 2 * V)); linarith
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 n.1
        refine h4.trans ?_
        have e : exp (-(V / (thirdMoment μ + 1) ^ 2)) ^ n.1 = exp (-(V / a ^ 2)) := by
          rw [← exp_nat_mul, hHn]; congr 1; field_simp
        rw [e]
        have h5 := exp_scale ha0 ha1' hV1
        have h6 : exp (-(V / (1 / 10) ^ 2)) ≤ (mvE 100000000 1000000 0 (rw' ws i) : ℕ) / S0 := by
          unfold mvE
          refine expU_ub ?_
          have e3 : Nat.div (Nat.mul 100000000 (rw' ws i).2.2.1) 1000000 =
              100000000 * (rw' ws i).2.2.1 / 1000000 := rfl
          rw [e3]
          have := floor_le (100000000 * (rw' ws i).2.2.1) 1000000
          push_cast at this
          rw [div_le_iff₀ hS, hVd]
          refine this.trans (le_of_eq ?_); field_simp; ring
        have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ a / (1 / 10))
        refine h5.trans (h7.trans (le_of_eq ?_)); ring
      have h1 := integral_cells (N := 800) (by norm_num) i3 (k0 := 80) (k1 :=
          800) (by norm_num) le_rfl hb3
      have e1 : ((80 : ℕ) : ℝ) / ((800 : ℕ) : ℝ) = 1 / 10 := by norm_num
      have e2 : ((800 : ℕ) : ℝ) / ((800 : ℕ) : ℝ) = 1 := by norm_num
      rw [e1, e2] at h1
      refine h1.trans ?_
      have hdl : (ws.drop 80).length = 720 := by rw [List.length_drop, hW.len]
      have hB := loopB_ub (nx := nxE) (qv := mvE 100000000 1000000) (ws := ws.drop 80) (s :=
          0) (A := 0)
        (q := fun i => (mvE 100000000 1000000 0 (rw' ws (80 + i)) : ℕ) / S0) (fun _ => 0) rfl
        (fun i _ => rfl) (fun i _ => by rw [rw'_drop]; exact ⟨by positivity, le_rfl⟩)
      rw [hdl, Nat.cast_zero, zero_div, zero_add] at hB
      have hsum : ∑ i ∈ Finset.Ico 80 800, ((rw' ws i).1 : ℝ) / S0 *
          (10 * a * ((mvE 100000000 1000000 0 (rw' ws i) : ℕ) / S0)) =
          10 * a * ∑ i ∈ Finset.range 720, ((rw' (ws.drop 80) i).1 : ℝ) / S0 *
            ((mvE 100000000 1000000 0 (rw' ws (80 + i)) : ℕ) / S0) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rw'_drop]; ring
      rw [hsum]
      have h3 : ((loopB nxE (mvE 100000000 1000000) (ws.drop 80) 0 0 : ℕ) : ℝ) / S0 ≤ 293 / 10000 :=
          by
        rw [div_le_iff₀ hS, hSe]
        have : ((loopB nxE (mvE 100000000 1000000) (ws.drop 80) 0 0 : ℕ) : ℝ) ≤
            ((29300000000 : ℕ) : ℝ) :=
          Nat.cast_le.2 hS3
        push_cast at this; linarith
      have h4 := mul_le_mul_of_nonneg_left (hB.trans h3) (by positivity : 0 ≤ 10 * a)
      have h5 := div_le_div_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ ((800 : ℕ) : ℝ))
      refine h5.trans ?_
      push_cast; linarith
    have g4 := tail_small ha0 ha1'
    rw [← hT] at g4
    -- collect
    have hpi : 105 / 100 / (π * r) ≤ 1 / r * (105 / 100 / 3.1415) := by
      have : (3.1415 : ℝ) ≤ π := pi_gt_d4.le
      rw [div_mul_eq_div_div]
      have h1 : 105 / 100 / π ≤ 105 / 100 / 3.1415 := by gcongr
      calc 105 / 100 / π / r ≤ 105 / 100 / 3.1415 / r := by gcongr
        _ = _ := by ring
    have g1' : 105 / 100 / (π * r) * (α * (15315 / 30000) + γ * (526 / 500)) ≤
        1 / r * (α * (((170700000000 : ℕ) : ℝ) / S0) + γ * (((351700000000 : ℕ) : ℝ) / S0)) := by
      refine (mul_le_mul_of_nonneg_right hpi (by positivity)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e1 : (((170700000000 : ℕ) : ℝ) / S0) = 1707 / 10000 := by rw [hSe]; norm_num
      have e2 : (((351700000000 : ℕ) : ℝ) / S0) = 3517 / 10000 := by rw [hSe]; norm_num
      rw [e1, e2, mul_add]
      refine add_le_add ?_ ?_
      · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by norm_num) hα
      · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by norm_num) hγ
    have e3 : (((204200000000 : ℕ) : ℝ) / S0) = 2042 / 10000 := by rw [hSe]; norm_num
    rw [e3]
    linarith only [g1, g1', g2, g3, g4, ha0]
  rw [abs_le]
  constructor
  · have := key (-1) (Or.inr rfl); linarith
  · have := key 1 (Or.inl rfl); linarith

end

/-! ### Assembly -/

section
open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel

variable {μ : Measure ℝ}

/-- the side condition on `k` in the large-`n` cells -/
private def kOK : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | al, c :: cs => (Nat.ble 8530 al || Nat.ble c.2 390) && kOK c.1 cs

private lemma coverP_lt (hkc : RealPart) {ws : List Row} (hW : RowsOK 400 ws)
    (h : IsStandardizedLaw μ)
    (n : ℕ+) (hn : n.1 < 64) {rn lim : ℕ} (hrn : n.1 * (S0 * S0) ≤ rn * rn) (x : ℝ) :
    ∀ {cs : List (ℕ × ℕ)} {bl : ℕ}, 10000 ≤ bl → coverP ws n.1 rn lim bl cs = true →
      (bl : ℝ) / 10000 < thirdMoment μ → thirdMoment μ ≤ (lim : ℝ) / 10000 →
      |cdf (normalizedLaw μ n) x - normalCDF x| ≤ 4395 / 10000 * thirdMoment μ / √(n.1 : ℝ)
  | [], bl, _, hc, h1, h2 => by
    have hl : lim ≤ bl := Nat.le_of_ble_eq_true hc
    have hl' : (lim : ℝ) / 10000 ≤ (bl : ℝ) / 10000 := by gcongr
    exact absurd (h2.trans hl') (not_le.2 h1)
  | c :: cs, bl, hbl, hc, h1, h2 => by
    unfold coverP at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have c1 : bl ≤ c.1 := Nat.le_of_ble_eq_true c1
    rcases le_or_gt (thirdMoment μ) ((c.1 : ℝ) / 10000) with hq | hq
    · exact cellP_sound hkc hW h n hn hrn hbl c2 h1.le hq x
    · exact coverP_lt hkc hW h n hn hrn x (hbl.trans c1) c3 hq h2

private lemma coverP_sound (hkc : RealPart) {ws : List Row} (hW : RowsOK 400 ws)
    (h : IsStandardizedLaw μ)
    (n : ℕ+) (hn : n.1 < 64) {rn lim : ℕ} (hrn : n.1 * (S0 * S0) ≤ rn * rn) (x : ℝ)
    {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} (hc : coverP ws n.1 rn lim 10000 (c :: cs) = true)
    (h2 : thirdMoment μ ≤ (lim : ℝ) / 10000) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤ 4395 / 10000 * thirdMoment μ / √(n.1 : ℝ) := by
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  unfold coverP at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have c1 : 10000 ≤ c.1 := Nat.le_of_ble_eq_true c1
  rcases le_or_gt (thirdMoment μ) ((c.1 : ℝ) / 10000) with hq | hq
  · exact cellP_sound hkc hW h n hn hrn le_rfl c2 (by push_cast; linarith) hq x
  · exact coverP_lt hkc hW h n hn hrn x c1 c3 hq h2

private lemma coverE_sound (hkc : RealPart) {ws : List Row} (hW : RowsOK 800 ws)
    (h0 : ∀ i < 800, (rw' ws i).2.1 = 0) (h : IsStandardizedLaw μ)
    (n : ℕ+) (hn : 22 ≤ n.1) {lim : ℕ} (x : ℝ) :
    ∀ {cs : List (ℕ × ℕ)} {al : ℕ}, 0 < al → coverE ws lim al cs = true → kOK al cs = true →
      (al : ℝ) / 10000 < (thirdMoment μ + 1) / √(n.1 : ℝ) →
      (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ (lim : ℝ) / 10000 →
      |cdf (normalizedLaw μ n) x - normalCDF x| ≤ 4395 / 10000 * thirdMoment μ / √(n.1 : ℝ)
  | [], al, _, hc, _, h1, h2 => by
    have hl : lim ≤ al := Nat.le_of_ble_eq_true hc
    have hl' : (lim : ℝ) / 10000 ≤ (al : ℝ) / 10000 := by gcongr
    exact absurd (h2.trans hl') (not_le.2 h1)
  | c :: cs, al, hal, hc, hk, h1, h2 => by
    unfold coverE at hc
    unfold kOK at hk
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    rw [Bool.and_eq_true, Bool.or_eq_true] at hk
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have c1 : al ≤ c.1 := Nat.le_of_ble_eq_true c1
    rcases le_or_gt ((thirdMoment μ + 1) / √(n.1 : ℝ)) ((c.1 : ℝ) / 10000) with hq | hq
    · exact cellE_sound hkc hW h0 h n hn hal c2
        (hk.1.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true) h1.le hq x
    · exact coverE_sound hkc hW h0 h n hn x (hal.trans_le c1) c3 hk.2 hq h2

/-! ### Kernel evaluations -/

private lemma duals_head : ⟨0, 500000000000, 99171900000⟩ ∈ duals := by
  unfold duals; exact List.mem_cons_self

private def chkP (c : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  Nat.ble (c.1 * (S0 * S0)) (c.2.1 * c.2.1) && Nat.ble (c.1 * 517790025) (c.2.2.1 * c.2.2.1) &&
    !c.2.2.2.isEmpty && coverP gridP.rows c.1 c.2.1 c.2.2.1 10000 c.2.2.2
private def chkE (s : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  coverE gridE.rows s.2.1 s.1 s.2.2 && kOK s.1 s.2.2

private lemma le_of_ble {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

private lemma kappa_majorant (k1 : trigLoop dualChk 896 0 (2 * S0) S0 0 = true) (y : ℝ)
    (hy : 0 ≤ y) :
    cos y ≤ 1 - 1 / 2 * y ^ 2 + 992 / 10000 * y ^ 3 := by
  have hd := dual_valid k1 duals_head hy
  clear k1
  have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy 3
  rw [Nat.cast_zero, zero_div, add_zero] at hd
  have e1 : ((500000000000 : ℕ) : ℝ) / 10 ^ 12 = 1 / 2 := by norm_num
  have e2 : ((99171900000 : ℕ) : ℝ) / 10 ^ 12 = 991719 / 10000000 := by norm_num
  rw [e1, e2] at hd
  linarith only [hd, hy3]

private lemma remote_rows {ws : List Row} (k6 : ws.length = 800)
    (k8 : (ws.drop 80).all (fun w => Nat.ble 5000000000 w.2.2.1) = true) (i : ℕ) (h1 : 80 ≤ i)
    (h2 : i < 800) : 5000000000 ≤ (rw' ws i).2.2.1 := by
  have hm : rw' ws i ∈ ws.drop 80 := by
    obtain ⟨j, rfl⟩ : ∃ j, i = 80 + j := ⟨i - 80, by omega⟩
    rw [← rw'_drop]
    unfold rw'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_drop]; omega)]
    exact List.getElem_mem _
  exact le_of_ble (List.all_eq_true.1 k8 _ hm)

/-- pointwise bound for all standardized laws and all positive `n`, from the kernel evaluations -/
private lemma pointwise_bound (k1 : trigLoop dualChk 896 0 (2 * S0) S0 0 = true)
    (k2 : trigLoop cubicChk 538 0 (2 * S0) S0 0 = true)
    (k3 : rowsChk 400 0 gridP.rows gridP.idx = true)
    (k4 : rowsChk 800 0 gridE.rows gridE.idx = true)
    (k5 : gridP.rows.length = 400) (k6 : gridE.rows.length = 800)
    (k7 : gridE.rows.all (fun w => Nat.beq w.2.1 0) = true)
    (k8 : (gridE.rows.drop 80).all (fun w => Nat.ble 5000000000 w.2.2.1) = true)
    (k9 : Nat.ble (loopB nxE (mvE 100000000 1000000) (gridE.rows.drop 80) 0 0) 29300000000 = true)
    (k10 : finE 204200000000 170700000000 351700000000 1000 0 = true)
    (kP : ∀ c ∈ cellsP, chkP c = true) (kPn : cellsP.map (fun c => c.1) = List.range' 1 21)
    (kE : ∀ s ∈ cellsE, chkE s = true)
    (kEs : cellsE.map (fun s => (s.1, s.2.1)) = [(1000, 2700), (2700, 4626), (4626, 5986),
        (5986, 32275)])
    (h : IsStandardizedLaw μ) (n : ℕ+) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤ 4395 / 10000 * thirdMoment μ / √(n.1 : ℝ) := by
  have hb := BerryEsseen.VanBeek.third_moment_ge_one h
  have hn' : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr : 0 < √(n.1 : ℝ) := Real.sqrt_pos.2 hn'
  have hr2 : √(n.1 : ℝ) ^ 2 = n.1 := Real.sq_sqrt hn'.le
  have hreal : RealPart := fun s hs hs2 y hy => hR_all k2 hs hs2 y hy
  -- large Lyapunov ratio: the trivial bound
  rcases le_or_gt (22755 / 10000 * √(n.1 : ℝ)) (thirdMoment μ) with htriv | hsmall
  · refine (pointwise_error_le_one μ n x).trans ?_
    rw [le_div_iff₀ hr]; linarith
  rcases Nat.lt_or_ge n.1 22 with hn | hn
  · -- fixed `n`
    have hW := rowsOK_of_chk k1 (N := 400) (by norm_num) k5 k3
    have hmem : n.1 ∈ cellsP.map (fun c => c.1) := by
      rw [kPn, List.mem_range'_1]; exact ⟨n.2, by omega⟩
    obtain ⟨c, hc, hcn⟩ := List.mem_map.1 hmem
    have hck := kP c hc
    obtain ⟨m, rn, lim, cs⟩ := c
    simp only at hcn
    subst hcn
    unfold chkP at hck
    simp only [Bool.and_eq_true] at hck
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hck
    have q1 := Nat.le_of_ble_eq_true q1
    have q2 := Nat.le_of_ble_eq_true q2
    cases cs with
    | nil => simp at q3
    | cons c cs =>
      refine coverP_sound hreal hW h n (by omega) q1 x q4 ?_
      refine hsmall.le.trans ?_
      rw [le_div_iff₀ (by norm_num)]
      have q2' : ((n.1 * 517790025 : ℕ) : ℝ) ≤ ((lim * lim : ℕ) : ℝ) := Nat.cast_le.2 q2
      push_cast at q2'
      refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg lim) |>.2
      have e : (22755 / 10000 * √(n.1 : ℝ) * 10000) ^ 2 = 517790025 * √(n.1 : ℝ) ^ 2 := by ring
      rw [e, hr2]
      have : (0 : ℝ) ≤ n.1 := hn'.le
      linarith
  · -- large `n`
    have hW := rowsOK_of_chk k1 (N := 800) (by norm_num) k6 k4
    have hget : ∀ i < 800, rw' gridE.rows i ∈ gridE.rows := fun i hi => by
      unfold rw'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    have h0 : ∀ i < 800, (rw' gridE.rows i).2.1 = 0 := fun i hi =>
      Nat.eq_of_beq_eq_true (List.all_eq_true.1 k7 _ (hget i hi))
    rcases le_or_gt ((thirdMoment μ + 1) / √(n.1 : ℝ)) (1 / 10) with ha | ha
    · have q1 := kappa_majorant k1
      have q2 := remote_rows k6 k8
      have q3 := le_of_ble k9
      exact small_scale hreal q1 hW h0 q2 q3 k10 h n ha x
    · have hseg : ∀ p q : ℕ, (p, q) ∈ cellsE.map (fun s => (s.1, s.2.1)) → 0 < p →
          (p : ℝ) / 10000 < (thirdMoment μ + 1) / √(n.1 : ℝ) →
          (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ (q : ℝ) / 10000 →
          |cdf (normalizedLaw μ n) x - normalCDF x| ≤ 4395 / 10000 * thirdMoment μ / √(n.1 : ℝ) :=
              by
        intro p q hpq hp h1 h2
        obtain ⟨s, hs, he⟩ := List.mem_map.1 hpq
        have hck := kE s hs
        obtain ⟨p', q', cs⟩ := s
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        unfold chkE at hck
        rw [Bool.and_eq_true] at hck
        exact coverE_sound hreal hW h0 h n hn x hp hck.1 hck.2 h1 h2
      rw [kEs] at hseg
      have hup : (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ 25 / 10 := by
        have hr4 : 469 / 100 ≤ √(n.1 : ℝ) := by
          refine Real.le_sqrt_of_sq_le ?_
          have : (22 : ℝ) ≤ n.1 := by exact_mod_cast hn
          norm_num; linarith
        rw [div_le_iff₀ hr]; linarith
      rcases le_or_gt ((thirdMoment μ + 1) / √(n.1 : ℝ)) (2700 / 10000) with a1 | a1
      · exact hseg 1000 2700 (by simp) (by norm_num) (by push_cast; linarith) (by
            push_cast; linarith)
      rcases le_or_gt ((thirdMoment μ + 1) / √(n.1 : ℝ)) (4626 / 10000) with a2 | a2
      · exact hseg 2700 4626 (by simp) (by norm_num) (by push_cast; linarith) (by
            push_cast; linarith)
      rcases le_or_gt ((thirdMoment μ + 1) / √(n.1 : ℝ)) (5986 / 10000) with a3 | a3
      · exact hseg 4626 5986 (by simp) (by norm_num) (by push_cast; linarith) (by
            push_cast; linarith)
      · exact hseg 5986 32275 (by simp) (by norm_num) (by push_cast; linarith) (by
            push_cast; linarith)

end

/-! ### Kernel evaluations -/

section

set_option maxRecDepth 100000 in
private theorem kv1 : trigLoop dualChk 896 0 (2 * S0) S0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv2 : trigLoop cubicChk 538 0 (2 * S0) S0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv3 : rowsChk 400 0 gridP.rows gridP.idx = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv4 : rowsChk 800 0 gridE.rows gridE.idx = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv5 : gridP.rows.length = 400 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv6 : gridE.rows.length = 800 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv7 : gridE.rows.all (fun w => Nat.beq w.2.1 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv8 : (gridE.rows.drop 80).all (fun w => Nat.ble 5000000000 w.2.2.1) = true :=
    by decide +kernel
set_option maxRecDepth 100000 in
private theorem kv9 :
    Nat.ble (loopB nxE (mvE 100000000 1000000) (gridE.rows.drop 80) 0 0) 29300000000 = true := by
  decide +kernel
private theorem kv10 : finE 204200000000 170700000000 351700000000 1000 0 = true :=
    by decide +kernel
private theorem kPn : cellsP.map (fun c => c.1) = List.range' 1 21 := by decide +kernel
private theorem kEs : cellsE.map (fun s => (s.1, s.2.1)) =
    [(1000, 2700), (2700, 4626), (4626, 5986), (5986, 32275)] := by decide +kernel

end

/-! ### Kernel evaluation of the cells -/

section
open MeasureTheory ProbabilityTheory BerryEsseenModel

set_option maxRecDepth 100000 in
private lemma kP0 : ((cellsP.drop 0).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP1 : ((cellsP.drop 2).take 1).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP2 : ((cellsP.drop 3).take 1).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP3 : ((cellsP.drop 4).take 1).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP4 : ((cellsP.drop 5).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP5 : ((cellsP.drop 7).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP6 : ((cellsP.drop 9).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP7 : ((cellsP.drop 11).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP8 : ((cellsP.drop 13).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP9 : ((cellsP.drop 15).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP10 : ((cellsP.drop 17).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kP11 : ((cellsP.drop 19).take 2).all chkP = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kE0 : ((cellsE.drop 0).take 1).all chkE = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kE1 : ((cellsE.drop 1).take 1).all chkE = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kE2 : ((cellsE.drop 2).take 1).all chkE = true := by decide +kernel

set_option maxRecDepth 100000 in
private lemma kE3 : ((cellsE.drop 3).take 1).all chkE = true := by decide +kernel

private lemma all_step {α : Type} {l : List α} {p : α → Bool} (i k : ℕ)
    (h1 : ((l.drop i).take k).all p = true) (h2 : (l.drop (i + k)).all p = true) :
    (l.drop i).all p = true := by
  rw [← List.take_append_drop k (l.drop i), List.all_append, h1, List.drop_drop, h2]; rfl

private lemma kP : ∀ c ∈ cellsP, chkP c = true := by
  have h : (cellsP.drop 0).all chkP = true :=
    all_step 0 2 kP0 <| all_step 2 1 kP1 <| all_step 3 1 kP2 <| all_step 4 1 kP3 <| all_step
    5 2 kP4 <| all_step 7 2 kP5 <| all_step 9 2 kP6 <| all_step 11 2 kP7 <| all_step 13 2
    kP8 <| all_step 15 2 kP9 <| all_step 17 2 kP10 <| all_step 19 2 kP11 <| by
      have : cellsP.drop 21 = [] := by decide +kernel
      rw [this]; rfl
  exact List.all_eq_true.1 h

private lemma kE : ∀ s ∈ cellsE, chkE s = true := by
  have h : (cellsE.drop 0).all chkE = true :=
    all_step 0 1 kE0 <| all_step 1 1 kE1 <| all_step 2 1 kE2 <| all_step 3 1 kE3 <| by
      have : cellsE.drop 4 = [] := by decide +kernel
      rw [this]; rfl
  exact List.all_eq_true.1 h

/-- The coefficient `4395 / 10000` is an admissible Berry–Esseen coefficient. -/
private lemma isAdmissible_4395 : BerryEsseenConstant.IsAdmissible (4395 / 10000) :=
  fun μ hμ n => (error_le_iff μ n _).2 fun x =>
    pointwise_bound kv1 kv2 kv3 kv4 kv5 kv6 kv7 kv8 kv9 kv10 kP kPn kE kEs hμ n x

end

end BerryEsseenWanted.UpperBound4395

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

namespace BerryEsseenWanted

/-- **Statement of the unverified Berry–Esseen bound 0.4395.** The proposition that the Berry–Esseen
constant $C_0$ is at most $0.4395$. Here $C_0$ is the infimum of the real numbers $C$ such that
for every probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third
absolute moment $\beta_3 = \int |x|^3 \, d\mu(x)$, and every integer $n \ge 1$, the distribution
function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, where $X_1, \dots, X_n$ are independent with
law $\mu$, satisfies $\sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)| \le C \beta_3 / \sqrt{n}$; here
$\Phi$ is the standard normal distribution function.

Source: catalogue C19a, upper row XL2026, explicitly unverified. No external
repository certificate or compiler-trusting proof is accepted by this request. -/
def xiaoLi2026UnverifiedUpperBound : Prop := value ≤ (4395 / 10000 : ℝ)

/-- **The unverified upper bound 0.4395 for the Berry–Esseen constant.** The Berry–Esseen
constant $C_0$ is at most $0.4395$. Here $C_0$ is the infimum of the real numbers $C$ such that
for every probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third
absolute moment $\beta_3 = \int |x|^3 \, d\mu(x)$, and every integer $n \ge 1$, the distribution
function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, where $X_1, \dots, X_n$ are independent with
law $\mu$, satisfies $\sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)| \le C \beta_3 / \sqrt{n}$; here
$\Phi$ is the standard normal distribution function.

Source: catalogue C19a, explicitly unverified XL2026 row. -/
theorem xiaoLi2026UnverifiedUpperBound_holds : xiaoLi2026UnverifiedUpperBound :=
  value_le_of_isAdmissible UpperBound4395.isAdmissible_4395

end BerryEsseenWanted
