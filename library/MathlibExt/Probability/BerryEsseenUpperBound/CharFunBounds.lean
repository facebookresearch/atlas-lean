/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenUpperBound.SmoothingInequality
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bounds for the characteristic function of a standardized law

Let `μ` be a probability measure on the real line with mean `0`, variance `1` and finite third
absolute moment `ρ`. Then `1 ≤ ρ` (`one_le_thirdMoment`), the modulus of the characteristic function
of `μ` at `u` is at most `modulusBound ρ |u|` (`norm_charFun_le_modulusBound`), and the distance of
the characteristic function at `u` to `exp (-u ^ 2 / 2)` is bounded in terms of `ρ` and `|u|` by
`norm_charFun_sub_normalCharFun_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set BerryEsseenModel

namespace MathlibExt.Probability.BerryEsseenUpperBound

/-- **Shape function of the modulus bound.** For a real number $w$, the number $1 - 1.273\,w$ if
$w \le 3/5$, and $(1 - w)^2 (1 + 2 w (1 - w))$ if $w > 3/5$. -/
noncomputable def modulusShape (w : ℝ) : ℝ :=
  if w ≤ 3 / 5 then 1 - 1273 / 1000 * w else (1 - w) ^ 2 * (1 + 2 * w * (1 - w))

/-- **Bound for the modulus of a characteristic function.** For real numbers $\rho$ and $u$, let
$w = (\rho + 1) u / (2\pi)$ and let $s$ be the shape function. The bound is
$\max\left(e^{-u^2/2}, \sqrt{1 - u^2 s(w)}\right)$ if $w \le 1$, where the square root of a negative
number is read as $0$, and it is $1$ if $w > 1$. -/
noncomputable def modulusBound (ρ u : ℝ) : ℝ :=
  if (ρ + 1) * u ≤ 2 * π then
    max (normalCharFun u) √(1 - u ^ 2 * modulusShape ((ρ + 1) * u / (2 * π)))
  else 1

/-! ### Elementary inequalities -/

/-- A differentiable function on the real line that is nonnegative at `0` and has a nonnegative
derivative on `[0, ∞)` is nonnegative on `[0, ∞)`. -/
private lemma nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (h : ∀ t, HasDerivAt f (f' t) t) (hp : ∀ t, 0 ≤ t → 0 ≤ f' t)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici (0 : ℝ))
    (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
    (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hp t (interior_subset ht))
  exact h0.trans (hm (Set.mem_Ici.mpr le_rfl) hx hx)

/-- For every real `x`, `exp (-x ^ 2 / 2) - (1 - x ^ 2 / 2) ≤ x ^ 4 / 8`. -/
private lemma normalCharFun_sub_le (x : ℝ) : normalCharFun x - (1 - x ^ 2 / 2) ≤ x ^ 4 / 8 := by
  have h : 0 ≤ 1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - exp (-(x ^ 2 / 2)) := by
    apply nonneg_of_hasDerivAt_nonneg (fun y => 1 - y + y ^ 2 / 2 - exp (-y))
      (fun y => -1 + y + exp (-y)) (by simp) _ _ _ (by positivity)
    · intro t
      have d := hasDerivAt_id' t
      exact (((d.const_sub 1).add ((d.pow 2).div_const 2)).sub d.neg.exp).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    · intro t _; linarith [add_one_le_exp (-t)]
  unfold normalCharFun
  rw [neg_div]
  linarith

/-! ### Taylor polynomials of the sine and the cosine -/

private lemma cos_taylor_four (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1 - cos x - x ^ 2 / 2 + x ^ 4 / 24 := by
  apply nonneg_of_hasDerivAt_nonneg (fun t => 1 - cos t - t ^ 2 / 2 + t ^ 4 / 24)
    (fun t => sin t - t + t ^ 3 / 6) (by simp) _ (fun t ht => by linarith [sin_ge_sub_cube ht]) x hx
  intro t
  have h := hasDerivAt_id' t
  exact ((((hasDerivAt_cos t).const_sub 1).sub ((h.pow 2).div_const 2)).add
      ((h.pow 4).div_const 24)).congr_deriv (by ring)

private lemma sin_taylor_five (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x - sin x - x ^ 3 / 6 + x ^ 5 / 120 := by
  apply nonneg_of_hasDerivAt_nonneg (fun t => t - sin t - t ^ 3 / 6 + t ^ 5 / 120) _
    (by simp) _ cos_taylor_four x hx
  intro t
  have h := hasDerivAt_id' t
  exact (((h.sub (hasDerivAt_sin t)).sub ((h.pow 3).div_const 6)).add
    ((h.pow 5).div_const 120)).congr_deriv (by ring)

private lemma cos_taylor_six (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := by
  apply nonneg_of_hasDerivAt_nonneg (fun t => cos t - 1 + t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720) _
    (by simp) _ sin_taylor_five x hx
  intro t
  have h := hasDerivAt_id' t
  exact (((((hasDerivAt_cos t).sub_const 1).add ((h.pow 2).div_const 2)).sub
    ((h.pow 4).div_const 24)).add ((h.pow 6).div_const 720)).congr_deriv (by ring)

private lemma sin_taylor_seven (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ sin x - x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040 := by
  apply nonneg_of_hasDerivAt_nonneg (fun t => sin t - t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) _
    (by simp) _ cos_taylor_six x hx
  intro t
  have h := hasDerivAt_id' t
  exact (((((hasDerivAt_sin t).sub h).add ((h.pow 3).div_const 6)).sub
    ((h.pow 5).div_const 120)).add ((h.pow 7).div_const 5040)).congr_deriv (by ring)

/-! ### An upper bound for the cosine -/

private lemma pi_sq_le : π ^ 2 ≤ 10 := by
  nlinarith [pi_pos, pi_lt_d2]

private lemma le_sin_pi_mul_of_le_half {s : ℝ} (hs : 0 ≤ s) (hl : s ≤ 1 / 2) :
    π * s * (1 - s) * (1 + s * (1 - s)) ≤ sin (π * s) := by
  have h0 : 0 ≤ π * s := by positivity
  have ht : (π * s) ^ 2 ≤ 5 / 2 := by
    rw [mul_pow]
    nlinarith [pi_sq_le, mul_nonneg (sub_nonneg.mpr pi_sq_le) (sq_nonneg s)]
  have h1 : π * s - (π * s) ^ 3 / 6 + (π * s) ^ 5 / 135 ≤ sin (π * s) := by
    linarith [sin_taylor_seven (π * s) h0, mul_nonneg (sub_nonneg.mpr ht) (pow_nonneg h0 5),
      pow_nonneg h0 5]
  have h2 : 0 ≤ 2 - s - π ^ 2 / 6 + π ^ 4 * s ^ 2 / 135 := by
    have ha : 0 ≤ 1 / 6 - 20 * s ^ 2 / 135 := by nlinarith
    have hb := mul_nonneg (sub_nonneg.mpr pi_sq_le) ha
    linarith [mul_nonneg (sq_nonneg (π ^ 2 - 10)) (sq_nonneg s), sq_nonneg (s - 1 / 2)]
  apply le_trans _ h1
  linarith [mul_nonneg (show 0 ≤ π * s ^ 3 by positivity) h2]

/-- For `0 ≤ s ≤ 1`, `π * s * (1 - s) * (1 + s * (1 - s)) ≤ sin (π * s)`. -/
private lemma le_sin_pi_mul {s : ℝ} (hs : 0 ≤ s) (hl : s ≤ 1) :
    π * s * (1 - s) * (1 + s * (1 - s)) ≤ sin (π * s) := by
  rcases le_total s (1 / 2) with h | h
  · exact le_sin_pi_mul_of_le_half hs h
  have h1 := le_sin_pi_mul_of_le_half (s := 1 - s) (by linarith) (by linarith)
  rw [mul_one_sub π s, sin_pi_sub] at h1
  linarith

/-- The polynomial `(1 - x) ^ 2 * (1 + 2 * x * (1 - x))`. -/
private noncomputable def cosineProfile (x : ℝ) : ℝ := (1 - x) ^ 2 * (1 + 2 * x * (1 - x))

/-- The number `2 * w * (1 - w) * (5 - 4 * w)`, which is minus the derivative at `w` of
`(1 - x) ^ 2 * (1 + 2 * x * (1 - x))`. -/
private noncomputable def cosineProfileSlope (w : ℝ) : ℝ := 2 * w * (1 - w) * (5 - 4 * w)

/-- For `|z| ≤ 2 * π`, `cos z ≤ 1 - z ^ 2 / 2 * P (|z| / (2 * π))` with the polynomial
`P x = (1 - x) ^ 2 * (1 + 2 * x * (1 - x))`. -/
private lemma cos_le_one_sub_cosineProfile (z : ℝ) (hz : |z| ≤ 2 * π) :
    cos z ≤ 1 - z ^ 2 / 2 * cosineProfile (|z| / (2 * π)) := by
  let s := |z| / (2 * π)
  have hs : 0 ≤ s := by unfold s; positivity
  have hl : s ≤ 1 := (div_le_one (by positivity)).mpr hz
  have h := le_sin_pi_mul hs hl
  have hn : 0 ≤ 1 - s := sub_nonneg.mpr hl
  have h' := pow_le_pow_left₀ (by positivity) h 2
  have ha : (π * s) ^ 2 * cosineProfile s ≤ sin (π * s) ^ 2 := by
    apply le_trans _ h'
    unfold cosineProfile
    linarith [mul_nonneg (sq_nonneg (π * s * (1 - s))) (sq_nonneg (s * (1 - s)))]
  have he : |z| = 2 * (π * s) := by unfold s; field_simp
  have he' : z ^ 2 = 4 * (π * s) ^ 2 := by rw [← sq_abs, he]; ring
  change cos z ≤ 1 - z ^ 2 / 2 * cosineProfile s
  rw [← Real.cos_abs, he, cos_two_mul, he']
  linarith [Real.sin_sq_add_cos_sq (π * s)]

/-- If `0 ≤ d` and `a - d * t` is at most `(1 - t) ^ 2 * (1 + 2 * t * (1 - t))` for every `t` in
`[0, 1]`, then `cos z ≤ 1 - a / 2 * z ^ 2 + d / (4 * π) * |z| ^ 3` for every real `z`. -/
private lemma cos_le_of_line_le_cosineProfile (a d : ℝ) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a - d * t ≤ cosineProfile t) (z : ℝ) :
    cos z ≤ 1 - (a / 2) * z ^ 2 + (d / (4 * π)) * |z| ^ 3 := by
  have he : 1 - (a / 2) * z ^ 2 + (d / (4 * π)) * |z| ^ 3 =
      1 - z ^ 2 / 2 * (a - d * (|z| / (2 * π))) := by
    rw [← sq_abs z]
    field_simp
    ring
  rw [he]
  rcases le_total |z| (2 * π) with hz | hz
  · apply (cos_le_one_sub_cosineProfile z hz).trans
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left (h _ (by positivity) ((div_le_one (by positivity)).mpr hz))
      (by positivity)
  · apply (cos_le_one z).trans
    have h1 := h 1 zero_le_one le_rfl
    simp only [cosineProfile, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_one] at h1
    have ht : 1 ≤ |z| / (2 * π) := (one_le_div (by positivity)).mpr hz
    have hx : a - d * (|z| / (2 * π)) ≤ 0 := by nlinarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ z ^ 2 / 2) hx]

/-- On `[0, 1]`, the line `1 - 1.273 * t` lies below `(1 - t) ^ 2 * (1 + 2 * t * (1 - t))`. -/
private lemma line_le_cosineProfile {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) :
    1 - (1273 / 1000) * t ≤ cosineProfile t := by
  have he : 0 ≤ 1273 / 1000 - (5 * t - 6 * t ^ 2 + 2 * t ^ 3) := by
    linarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (t - 3 / 5)),
      sq_nonneg (t - 3 / 5 + 1 / 80)]
  unfold cosineProfile
  linarith [mul_nonneg ht he]

/-- For `3 / 5 ≤ w ≤ 1`, the tangent at `w` to the graph of `(1 - t) ^ 2 * (1 + 2 * t * (1 - t))`
lies below that graph on `[0, 1]`. -/
private lemma tangent_le_cosineProfile {w : ℝ} (hw : 3 / 5 ≤ w) (hw' : w ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hl : t ≤ 1) :
    cosineProfile w + cosineProfileSlope w * w - cosineProfileSlope w * t ≤ cosineProfile t := by
  have h1 : 0 ≤ -5 + 12 * w - 6 * w ^ 2 := by nlinarith
  have h2 : 0 ≤ -5 + 12 * w - 6 * w ^ 2 + (6 - 4 * w) * t - 2 * t ^ 2 := by nlinarith
  unfold cosineProfile cosineProfileSlope
  linarith [mul_nonneg (sq_nonneg (t - w)) h2]

/-- For all real `ρ` and `u` there are `a` and `d ≥ 0` such that
`cos z ≤ 1 - a * z ^ 2 + d * |z| ^ 3` for every real `z`, and
`1 - 2 * a * u ^ 2 + 2 * d * u ^ 3 * (ρ + 1)` is at most the square of `modulusBound ρ u`. -/
private lemma exists_cos_le_and_le_modulusBound (ρ u : ℝ) : ∃ a d : ℝ, 0 ≤ d ∧
    (∀ z : ℝ, cos z ≤ 1 - a * z ^ 2 + d * |z| ^ 3) ∧
      1 - 2 * a * u ^ 2 + 2 * d * u ^ 3 * (ρ + 1) ≤ modulusBound ρ u ^ 2 := by
  unfold modulusBound
  split_ifs with h
  · let w := (ρ + 1) * u / (2 * π)
    have hw : w ≤ 1 := (div_le_one (by positivity)).mpr h
    have hh : ∃ a d : ℝ, 0 ≤ d ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → a - d * t ≤ cosineProfile t) ∧
        modulusShape w = a - d * w := by
      unfold modulusShape
      split_ifs with hs
      · exact ⟨1, 1273 / 1000, by norm_num, fun t ht hl => line_le_cosineProfile ht hl, rfl⟩
      · have hl : 3 / 5 ≤ w := le_of_not_ge hs
        have hd : 0 ≤ cosineProfileSlope w := by
          have h1 : 0 ≤ 1 - w := by linarith
          have h2 : 0 ≤ 5 - 4 * w := by linarith
          have h3 : 0 ≤ w := by linarith
          unfold cosineProfileSlope; positivity
        exact ⟨cosineProfile w + cosineProfileSlope w * w, cosineProfileSlope w, hd,
          fun t ht hu => tangent_le_cosineProfile hl hw ht hu, by unfold cosineProfile; ring⟩
    obtain ⟨a, d, hd, hl, he⟩ := hh
    refine ⟨a / 2, d / (4 * π), by positivity, cos_le_of_line_le_cosineProfile a d hd hl, ?_⟩
    have hx : 1 - 2 * (a / 2) * u ^ 2 + 2 * (d / (4 * π)) * u ^ 3 * (ρ + 1) =
        1 - u ^ 2 * modulusShape w := by
      rw [he]; unfold w; ring
    rw [hx]
    rcases le_total (1 - u ^ 2 * modulusShape w) 0 with h0 | h0
    · exact h0.trans (sq_nonneg _)
    exact (Real.sq_sqrt h0).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  · exact ⟨0, 0, le_rfl, fun z => by simpa using cos_le_one z, by simp⟩

/-! ### Moments and trigonometric integrals of a standardized law -/

/-- For every real `z`, `‖exp (i z) - (1 + i z - z ^ 2 / 2)‖ ≤ |z| ^ 3 / 6`. -/
private lemma norm_cexp_mul_I_sub_le (z : ℝ) :
    ‖Complex.exp ((z : ℂ) * Complex.I) - (1 + (z : ℂ) * Complex.I - ↑(z ^ 2 / 2 : ℝ))‖ ≤
      |z| ^ 3 / 6 := by
  let w := (z : ℂ) * Complex.I
  let f := fun t : ℝ => Complex.exp (w * t) * w ^ 3 * (1 - (t : ℂ)) ^ 2 / 2
  let F := fun t : ℝ =>
    Complex.exp (w * t) * (1 + w * (1 - (t : ℂ)) + w ^ 2 * (1 - (t : ℂ)) ^ 2 / 2)
  have hd (t : ℝ) : HasDerivAt F (f t) t := by
    have a : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
    have b := a.const_sub (1 : ℂ)
    have c := (a.const_mul w).cexp
    exact (c.mul (((b.const_mul w).const_add 1).add
      (((b.pow 2).const_mul (w ^ 2)).div_const 2))).congr_deriv
      (by unfold f; simp only [Pi.add_apply, Pi.pow_apply]; ring)
  have he : (∫ t in (0 : ℝ)..1, f t) =
      Complex.exp ((z : ℂ) * Complex.I) - (1 + (z : ℂ) * Complex.I - ↑(z ^ 2 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
    simp [F, w, mul_pow, Complex.I_sq]
    ring
  rw [← he, intervalIntegral.integral_of_le zero_le_one]
  refine (norm_integral_le_integral_norm f).trans ?_
  have hn (t : ℝ) : ‖f t‖ = |z| ^ 3 * (1 - t) ^ 2 / 2 := by
    have h : ‖Complex.exp (w * t)‖ = 1 := by
      rw [show w * t = ↑(z * t) * Complex.I by unfold w; push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    unfold f
    rw [norm_div, norm_mul, norm_mul, h, one_mul, norm_pow, norm_pow,
      show (1 : ℂ) - t = ↑(1 - t : ℝ) by simp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [w]
  simp only [hn]
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -|z| ^ 3 * (1 - t) ^ 3 / 6)]
  · exact le_of_eq (by simp; ring)
  · intro t _
    exact (((((hasDerivAt_id' t).const_sub 1).pow 3).const_mul (-|z| ^ 3)).div_const 6).congr_deriv
      (by ring)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Under a standardized law, `x` and `x ^ 2` are integrable and the mean of `x ^ 2` is `1`. -/
private lemma integrable_id_and_sq {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) :
    Integrable id μ ∧ Integrable (fun x : ℝ => x ^ 2) μ ∧ (∫ x, x ^ 2 ∂μ) = 1 := by
  let := hμ.probability
  have hm : MemLp id 2 μ := hμ.third_moment.mono_exponent (by norm_num)
  have hv := hμ.variance_one
  rw [variance_eq_sub hm] at hv
  simp only [Pi.pow_apply, id_eq, hμ.mean_zero] at hv
  refine ⟨hm.integrable (by norm_num), hm.integrable_sq, ?_⟩
  simpa using hv

/-- **The third absolute moment of a standardized law is at least one.** If $\mu$ is a probability
measure on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment, then
$\int |x|^3\,d\mu(x) \ge 1$. -/
theorem one_le_thirdMoment {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) : 1 ≤ thirdMoment μ := by
  let := hμ.probability
  obtain ⟨_, h2, he⟩ := integrable_id_and_sq hμ
  have h : (∫ x : ℝ, 3 * x ^ 2 ∂μ) ≤ ∫ x : ℝ, 2 * |x| ^ 3 + 1 ∂μ := by
    apply integral_mono (h2.const_mul 3) (((thirdMoment_integrable hμ).const_mul 2).add
      (integrable_const _))
    intro x
    change 3 * x ^ 2 ≤ 2 * |x| ^ 3 + 1
    rw [← sq_abs x]
    nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (show 0 ≤ 2 * |x| + 1 by positivity)]
  rw [integral_const_mul, integral_add ((thirdMoment_integrable hμ).const_mul 2)
    (integrable_const _), integral_const_mul, he, integral_const, probReal_univ, one_smul] at h
  unfold thirdMoment
  linarith

/-- The characteristic function of a standardized law with third absolute moment `ρ` differs from
`1 - u ^ 2 / 2` at `u` by at most `ρ * |u| ^ 3 / 6` in norm, and by a number with nonnegative real
part. -/
private lemma charFun_sub_one_sub_sq_le {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (u : ℝ) :
    ‖charFun μ u - ↑(1 - u ^ 2 / 2 : ℝ)‖ ≤ thirdMoment μ * |u| ^ 3 / 6 ∧
      0 ≤ (charFun μ u - ↑(1 - u ^ 2 / 2 : ℝ)).re := by
  let := hμ.probability
  obtain ⟨h1, h2, he⟩ := integrable_id_and_sq hμ
  let p (x : ℝ) : ℂ := 1 + ↑(u * x) * Complex.I - ↑((u * x) ^ 2 / 2 : ℝ)
  have hi : Integrable (fun x : ℝ => Complex.exp (↑(u * x) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have ht : Integrable (fun x : ℝ => (↑(u * x) : ℂ) * Complex.I) μ :=
    (h1.const_mul u).ofReal.mul_const _
  have hq : Integrable (fun x : ℝ => (u * x) ^ 2 / 2) μ := by
    simp only [mul_pow]
    exact (h2.const_mul _).div_const _
  have hp : Integrable p μ := ((integrable_const _).add ht).sub hq.ofReal
  have hp' : (∫ x, p x ∂μ) = ↑(1 - u ^ 2 / 2 : ℝ) := by
    unfold p
    have ht2 : Integrable (fun x : ℝ => (1 : ℂ) + ↑(u * x) * Complex.I) μ :=
      (integrable_const _).add ht
    have hq2 : Integrable (fun x : ℝ => (↑((u * x) ^ 2 / 2 : ℝ) : ℂ)) μ := hq.ofReal
    rw [integral_sub ht2 hq2, integral_add (integrable_const _) ht,
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul, hμ.mean_zero, integral_div]
    simp only [mul_pow, integral_const_mul, he]
    simp
  have hw : charFun μ u = ∫ x, Complex.exp (↑(u * x) * Complex.I) ∂μ := by
    simp [charFun_apply_real]
  rw [hw, ← hp', ← integral_sub hi hp]
  constructor
  · apply le_trans (norm_integral_le_integral_norm _)
    calc _ ≤ ∫ x, |u| ^ 3 * |x| ^ 3 / 6 ∂μ := by
          apply integral_mono ((hi.sub hp).norm)
            (((thirdMoment_integrable hμ).const_mul _).div_const _)
          intro x
          have h := norm_cexp_mul_I_sub_le (u * x)
          rw [abs_mul, mul_pow |u|] at h
          simpa only [Pi.sub_apply, p] using h
      _ = _ := by rw [integral_div, integral_const_mul, mul_comm]; rfl
  · have hr := integral_re (hi.sub hp)
    simp only [RCLike.re_eq_complex_re, Pi.sub_apply] at hr
    rw [← hr]
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply, p, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.exp_ofReal_mul_I_re]
    linarith [Real.one_sub_sq_div_two_le_cos (x := u * x)]

/-- For all real `x` and `y`,
`|x - y| ^ 3 ≤ |x| ^ 3 + |y| ^ 3 + (|x| + |y|) * (|x| * |y| - 2 * x * y)`. -/
private lemma abs_sub_pow_three_le (x y : ℝ) :
    |x - y| ^ 3 ≤ |x| ^ 3 + |y| ^ 3 + (|x| + |y|) * (|x| * |y| - 2 * x * y) := by
  have h (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a) :
      (a - b) ^ 3 ≤ a ^ 3 + b ^ 3 + (a + b) * (a * b - 2 * a * b) := by
    nlinarith [mul_nonneg hb (sq_nonneg (a - b))]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    rcases le_total y x with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact h x y hx hy hxy
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [h y x hy hx hxy]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by linarith : x - y ≤ 0)]
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    rcases le_total y x with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [h (-y) (-x) (by linarith) (by linarith) (by linarith)]
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [h (-x) (-y) (by linarith) (by linarith) (by linarith)]

/-- The integral of `x * |x|` with respect to `μ`. -/
private noncomputable def signedSquareMean (μ : Measure ℝ) : ℝ := ∫ x, x * |x| ∂μ

/-- Let `μ` be a standardized law with third absolute moment `ρ`, `f` integrable, `0 ≤ e`, and
`f x ≤ a + b * x + c * x ^ 2 + d * |x| ^ 3 + e * |x| + r * (x * |x|)` for every real `x`. Then the
mean of `f` is at most `a + c + d * ρ + e + r * s`, where `s` is the mean of `x * |x|`. -/
private lemma integral_le_of_le_cubic {μ : Measure ℝ} (hμ : IsStandardizedLaw μ)
    {f : ℝ → ℝ} (hf : Integrable f μ) (a b c d e r : ℝ) (he : 0 ≤ e)
    (h : ∀ x : ℝ, f x ≤ a + b * x + c * x ^ 2 + d * |x| ^ 3 + e * |x| + r * (x * |x|)) :
    (∫ x, f x ∂μ) ≤ a + c + d * thirdMoment μ + e + r * signedSquareMean μ := by
  let := hμ.probability
  obtain ⟨h1, h2, hs⟩ := integrable_id_and_sq hμ
  have hab : Integrable (fun x : ℝ => |x|) μ := h1.abs
  have hma : (∫ x, |x| ∂μ) ≤ 1 := by
    have h' : (∫ x, 2 * |x| ∂μ) ≤ ∫ x, x ^ 2 + 1 ∂μ := by
      refine integral_mono (hab.const_mul 2) (h2.add (integrable_const _)) fun x => ?_
      change 2 * |x| ≤ x ^ 2 + 1
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    rw [integral_const_mul, integral_add h2 (integrable_const _), hs, integral_const,
      probReal_univ, one_smul] at h'
    linarith
  have hr : Integrable (fun x : ℝ => x * |x|) μ := by
    refine h2.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [sq_abs, ← pow_two]
  have h3 := thirdMoment_integrable hμ
  have hi : Integrable (fun x : ℝ =>
      a + b * x + c * x ^ 2 + d * |x| ^ 3 + e * |x| + r * (x * |x|)) μ :=
    (((((integrable_const _).add (h1.const_mul b)).add (h2.const_mul c)).add
      (h3.const_mul d)).add (hab.const_mul e)).add (hr.const_mul r)
  apply le_trans (integral_mono hf hi h)
  have h1' : Integrable (fun x : ℝ => x) μ := h1
  have hi1 : Integrable (fun x : ℝ => a + b * x) μ := (integrable_const _).add (h1.const_mul b)
  have hi2 : Integrable (fun x : ℝ => a + b * x + c * x ^ 2) μ := hi1.add (h2.const_mul c)
  have hi3 : Integrable (fun x : ℝ => a + b * x + c * x ^ 2 + d * |x| ^ 3) μ :=
    hi2.add (h3.const_mul d)
  have hi4 : Integrable (fun x : ℝ => a + b * x + c * x ^ 2 + d * |x| ^ 3 + e * |x|) μ :=
    hi3.add (hab.const_mul e)
  rw [integral_add hi4 (hr.const_mul _), integral_add hi3 (hab.const_mul _),
    integral_add hi2 (h3.const_mul _), integral_add hi1 (h2.const_mul _),
    integral_add (integrable_const _) (h1'.const_mul _), integral_const_mul b, hμ.mean_zero]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
    hs, mul_zero, mul_one, add_zero, thirdMoment, signedSquareMean]
  linarith [mul_le_of_le_one_right he hma]

/-- Under a standardized law, `cos (u * x)` and `sin (u * x)` are integrable, and their means are
the real and the imaginary part of the characteristic function at `u`. -/
private lemma integral_cos_and_sin {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (u : ℝ) :
    (∫ x, cos (u * x) ∂μ) = (charFun μ u).re ∧ (∫ x, sin (u * x) ∂μ) = (charFun μ u).im ∧
      Integrable (fun x => cos (u * x)) μ ∧ Integrable (fun x => sin (u * x)) μ := by
  let := hμ.probability
  have hi : Integrable (fun x : ℝ => Complex.exp (↑(u * x) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hw : charFun μ u = ∫ x, Complex.exp (↑(u * x) * Complex.I) ∂μ := by
    simp [charFun_apply_real]
  rw [hw]
  constructor
  · simpa only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] using integral_re hi
  refine ⟨?_, ?_, ?_⟩
  · simpa only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im] using integral_im hi
  · exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
  · exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _)

/-- Let `0 ≤ d` and `cos z ≤ 1 - a * z ^ 2 + d * |z| ^ 3` for every real `z`. Then the
characteristic function of a standardized law with third absolute moment `ρ` has, at every real `u`,
squared norm at most `1 - 2 * a * u ^ 2 + 2 * d * |u| ^ 3 * (ρ + 1)`. -/
private lemma norm_charFun_sq_le {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (u a d : ℝ) (hd : 0 ≤ d)
    (hc : ∀ z : ℝ, cos z ≤ 1 - a * z ^ 2 + d * |z| ^ 3) :
    ‖charFun μ u‖ ^ 2 ≤ 1 - 2 * a * u ^ 2 + 2 * d * |u| ^ 3 * (thirdMoment μ + 1) := by
  let := hμ.probability
  obtain ⟨hre, him, h1, h2⟩ := integral_cos_and_sin hμ u
  let A := a * u ^ 2
  let D := d * |u| ^ 3
  have hp : 0 ≤ D := by unfold D; positivity
  let z := charFun μ u
  let f (x : ℝ) := cos (u * x) * z.re + sin (u * x) * z.im
  have hi : Integrable f μ := (h1.mul_const _).add (h2.mul_const _)
  have hx (x : ℝ) : f x ≤ 1 - A + D * thirdMoment μ + (-2 * D * signedSquareMean μ) * x +
      (D - A) * x ^ 2 + D * |x| ^ 3 + D * |x| + 0 * (x * |x|) := by
    have hci : Integrable (fun y => cos (u * (x - y))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
    have he : f x = ∫ y, cos (u * (x - y)) ∂μ := by
      simp only [mul_sub, cos_sub, integral_add (h1.const_mul _) (h2.const_mul _),
        integral_const_mul, hre, him]; rfl
    rw [he]
    apply le_trans (integral_le_of_le_cubic hμ hci (1 - A * x ^ 2 + D * |x| ^ 3)
      (2 * A * x - 2 * D * x * |x|) (-A + D * |x|) D (D * x ^ 2) (-2 * D * x) (by positivity) ?_)
    · exact le_of_eq (by ring)
    intro y
    apply le_trans (hc _)
    rw [abs_mul, mul_pow, mul_pow]
    have ht := mul_le_mul_of_nonneg_left (abs_sub_pow_three_le x y) hp
    unfold A D at *
    linarith only [ht, congrArg (fun w => d * |u| ^ 3 * w * |y|) (sq_abs x),
      congrArg (fun w => d * |u| ^ 3 * w * |x|) (sq_abs y)]
  have h := integral_le_of_le_cubic hμ hi (1 - A + D * thirdMoment μ) (-2 * D * signedSquareMean μ)
    (D - A) D D 0 hp hx
  unfold f at h
  rw [integral_add (h1.mul_const _) (h2.mul_const _), integral_mul_const, integral_mul_const,
    hre, him] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold z A D at h
  linarith

/-! ### Bounds for the characteristic function of a standardized law -/

/-- **The modulus bound dominates the Gaussian.** For all real $\rho$ and $u$, the number
$e^{-u^2/2}$ is at most the modulus bound at $\rho$ and $u$. -/
theorem normalCharFun_le_modulusBound (ρ u : ℝ) : normalCharFun u ≤ modulusBound ρ u := by
  unfold modulusBound
  split_ifs
  · exact le_max_left _ _
  · exact exp_le_one_iff.mpr (by nlinarith)

/-- **Bound for the modulus of the characteristic function of a standardized law.** Let $\mu$ be a
probability measure on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment
$\rho$, and let $f$ be its characteristic function. Then for every real $u$, $|f(u)|$ is at most the
modulus bound at $\rho$ and $|u|$. -/
theorem norm_charFun_le_modulusBound {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (u : ℝ) :
    ‖charFun μ u‖ ≤ modulusBound (thirdMoment μ) |u| := by
  obtain ⟨a, d, hd, hc, hm⟩ := exists_cos_le_and_le_modulusBound (thirdMoment μ) |u|
  rw [sq_abs] at hm
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    ((exp_pos _).le.trans (normalCharFun_le_modulusBound _ _)) two_ne_zero).mp
      ((norm_charFun_sq_le hμ u a d hd hc).trans hm)

/-- **Distance of a characteristic function to the Gaussian one.** Let $\mu$ be a probability
measure on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment $\rho$, and let
$f$ be its characteristic function. Then for every real $u$,
$$\left|f(u) - e^{-u^2/2}\right| \le \sqrt{(\rho |u|^3 / 6)^2 + (|u|^4 / 8)^2}.$$ -/
theorem norm_charFun_sub_normalCharFun_le {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (u : ℝ) :
    ‖charFun μ u - (normalCharFun u : ℂ)‖ ≤
      √((thirdMoment μ * |u| ^ 3 / 6) ^ 2 + (|u| ^ 4 / 8) ^ 2) := by
  have h := charFun_sub_one_sub_sq_le hμ u
  have hb : 0 ≤ normalCharFun u - (1 - u ^ 2 / 2) := by
    unfold normalCharFun; linarith [add_one_le_exp (-(u ^ 2) / 2)]
  rw [Even.pow_abs (by decide : Even 4)]
  apply Real.le_sqrt_of_sq_le
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h.1 2
  have h2 := mul_nonneg h.2 hb
  have h3 := pow_le_pow_left₀ hb (normalCharFun_sub_le u) 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  linarith

end MathlibExt.Probability.BerryEsseenUpperBound
