/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenUpperBound.CharFunBounds
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import Mathlib.Probability.CentralLimitTheorem

/-!
# An envelope for the smoothing error of a normalized sum

Let `μ` be a probability measure on the real line with mean `0`, variance `1` and finite third
absolute moment `ρ`, and let `n` be a positive integer. The function `envelope` has two parameters,
which take the values `√n / ρ` and `1 / ρ`. If it has the integral bound `HasIntegralBound` at these
values, then the Kolmogorov error of `μ` at `n` is at most `0.5129 * ρ / √n`
(`kolmogorovError_le_of_hasIntegralBound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set BerryEsseenModel

namespace MathlibExt.Probability.BerryEsseenUpperBound

/-- **Cotangent bound.** For a real number $t \ne -1$, the number
$\frac{t}{\pi}\left(\frac{2}{1 + t} + \frac32 (1 - t)\right)$. -/
noncomputable def cotangentBound (t : ℝ) : ℝ := t * (2 / (1 + t) + 3 / 2 * (1 - t)) / π

/-- **Kernel weight.** For a real number $t$, the number $\sqrt{(1 - t)^2 + c(t)^2}$, where $c(t)$
is the cotangent bound. -/
noncomputable def kernelWeight (t : ℝ) : ℝ := √((1 - t) ^ 2 + cotangentBound t ^ 2)

/-- **Truncated series of the logarithm.** For a real number $x \ne 2$, the number
$\frac{2}{2 - x}\left(1 + \frac{z^2}{3} + \frac{z^4}{5}\right)$ with $z = \frac{x}{2 - x}$. -/
noncomputable def negLogRatio (x : ℝ) : ℝ :=
  let z := x / (2 - x)
  2 / (2 - x) * (1 + z ^ 2 / 3 + z ^ 4 / 5)

/-- **Decay rate.** For real numbers $y$ and $h$, the number $\min(1, h\,p(\min(y h, 1)))$, where
$p$ is the truncated series `negLogRatio`. -/
noncomputable def decayRate (y h : ℝ) : ℝ := min 1 (h * negLogRatio (min (y * h) 1))

/-- **Envelope of the smoothing error.** For real numbers $m$, $l$ and $t \ne 0$, put $x = \pi t$,
let $w$ be the kernel weight, let $R$ be the decay rate at $(l x)^2$ and $s((1 + l) t / 2)$, where
$s$ is the shape function of the modulus bound, and put $G = e^{-(m x)^2/2}$. The envelope is the
smaller of the numbers
$$\frac{1 - t}{t}\,w(1 - t)\,e^{-(m x)^2 R/2} + \frac{G}{x}$$
and
$$\frac{(1 - t)\,w(1 - t)\,m^2 \pi^3 t^2}{6} \sqrt{1 + (3 l^2 x/4)^2}\;e^{-(m^2 - l^2) x^2 R/2} +
w(t)\,G.$$ -/
noncomputable def envelope (m l t : ℝ) : ℝ :=
  let x := π * t
  let R := decayRate ((l * x) ^ 2) (modulusShape ((1 + l) * t / 2))
  let high := (1 - t) / t * kernelWeight (1 - t) * exp (-(m * x) ^ 2 * R / 2) +
    normalCharFun (m * x) / x
  let low := (1 - t) * kernelWeight (1 - t) * m ^ 2 * π ^ 3 * t ^ 2 / 6 *
      √(1 + (3 * l ^ 2 * x / 4) ^ 2) * exp (-(m ^ 2 - l ^ 2) * x ^ 2 * R / 2) +
    kernelWeight t * normalCharFun (m * x)
  min high low

/-- **Integral bound for the envelope.** For real numbers $m \ne 0$ and $l$, the statement that some
function $E$, integrable on $(0, 1)$, is at every $t$ in $(0, 1)$ at least the envelope at $m$, $l$
and $t$, and satisfies
$$\int_0^1 E(t)\,dt + \frac{e^{-(\pi m)^2/2}}{\pi (\pi m)^2} \le \frac{0.5129}{m}.$$
The number $0.5129$ is the bound for the Berry–Esseen constant that is proved from this statement;
it is part of the definition. -/
def HasIntegralBound (m l : ℝ) : Prop :=
  ∃ E : ℝ → ℝ, IntegrableOn E (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, envelope m l t ≤ E t) ∧
    (∫ t in Ioo 0 1, E t) + normalCharFun (π * m) / (π * (π * m) ^ 2) ≤ 5129 / 10000 / m

/-! ### Bounds for the smoothing kernel -/

/-- The number `exp (-3 * s ^ 2 / 4) * (u * sin (π * s) + v * cos (π * s))` with
`u = -1 + 3 * s ^ 2 + 3 / 2 * s ^ 2 * (1 - s ^ 2)` and `v = s * (1 - s ^ 2) * π`. -/
private noncomputable def cotangentAux (s : ℝ) : ℝ :=
  exp (-3 * s ^ 2 / 4) * ((-1 + 3 * s ^ 2 + 3 / 2 * s ^ 2 * (1 - s ^ 2)) * sin (π * s) +
    s * (1 - s ^ 2) * π * cos (π * s))

/-- The number `21 / 2 - π ^ 2 - 9 / 4 * s ^ 2`. -/
private noncomputable def cotangentAuxRate (s : ℝ) : ℝ := 21 / 2 - π ^ 2 - 9 / 4 * s ^ 2

/-- The function `cotangentAux` has at `s` the derivative
`exp (-3 * s ^ 2 / 4) * (s * (1 - s ^ 2) * sin (π * s)) * (21 / 2 - π ^ 2 - 9 / 4 * s ^ 2)`. -/
private lemma hasDerivAt_cotangentAux (s : ℝ) : HasDerivAt cotangentAux
    (exp (-3 * s ^ 2 / 4) * (s * (1 - s ^ 2) * sin (π * s)) * cotangentAuxRate s) s := by
  have d := hasDerivAt_id' s
  have e := ((((d.pow 2).const_mul (-3)).div_const 4).exp)
  have f := ((d.pow 2).const_mul 3).const_add (-1)
  have h := (d.pow 2).const_sub 1
  have j := f.add (((d.pow 2).const_mul (3 / 2)).mul h)
  have k := d.const_mul π
  exact (e.mul ((j.mul k.sin).add (((d.mul h).mul_const π).mul k.cos))).congr_deriv
    (by simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, cotangentAuxRate]; ring)

/-- The function `cotangentAux` is nonnegative on `(0, 1)`. -/
private lemma cotangentAux_nonneg {t : ℝ} (ht : 0 < t) (hl : t < 1) : 0 ≤ cotangentAux t := by
  have hc := (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cotangentAux x).continuousAt)
  rcases le_total 0 (cotangentAuxRate t) with hp | hp
  · have hm : MonotoneOn cotangentAux (Icc 0 t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
        (fun x _ => (hasDerivAt_cotangentAux x).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      obtain ⟨ha, hb⟩ := hx
      have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha)
        (mul_lt_of_lt_one_right pi_pos (hb.trans hl))
      have hr : 0 ≤ cotangentAuxRate x := by unfold cotangentAuxRate at *; nlinarith
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
      exact mul_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg ha.le h1) hs.le)) hr
    have h := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
    simpa [cotangentAux] using h
  · have hm : AntitoneOn cotangentAux (Icc t 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (fun x _ => (hasDerivAt_cotangentAux x).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      obtain ⟨ha, hb⟩ := hx
      have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (ht.trans ha))
        (mul_lt_of_lt_one_right pi_pos hb)
      have hr : cotangentAuxRate x ≤ 0 := by unfold cotangentAuxRate at *; nlinarith
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos _).le
        (mul_nonneg (mul_nonneg (ht.trans ha).le h1) hs.le)) hr
    have h := hm (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl.le
    simpa [cotangentAux] using h

/-- For `0 < t < 1`, the number `1 / (π * t) - (1 / π + (1 - t) * cot (π * t))`, with the cotangent
written as a quotient, is nonnegative and at most `cotangentBound t`. -/
private lemma cotangent_bounds {t : ℝ} (ht : 0 < t) (hl : t < 1) :
    0 ≤ 1 / (π * t) - (1 / π + (1 - t) * (cos (π * t) / sin (π * t))) ∧
      1 / (π * t) - (1 / π + (1 - t) * (cos (π * t) / sin (π * t))) ≤ cotangentBound t := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht) (mul_lt_of_lt_one_right pi_pos hl)
  have hlo : π * t * cos (π * t) ≤ sin (π * t) := by
    have hd (s : ℝ) : HasDerivAt (fun y => sin (π * y) - π * y * cos (π * y))
        (π ^ 2 * s * sin (π * s)) s := by
      have h := (hasDerivAt_id' s).const_mul π
      exact (h.sin.sub (h.mul h.cos)).congr_deriv (by ring)
    have hm : MonotoneOn (fun y => sin (π * y) - π * y * cos (π * y)) (Icc 0 t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
        (fun s _ => (hd s).hasDerivWithinAt)
      intro s h
      rw [interior_Icc] at h
      exact mul_nonneg (mul_nonneg (sq_nonneg _) h.1.le) (sin_pos_of_pos_of_lt_pi
        (mul_pos pi_pos h.1) (mul_lt_of_lt_one_right pi_pos (h.2.trans hl))).le
    have h := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
    simpa [sub_nonneg] using h
  constructor
  · field_simp
    linarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hl.le)]
  · have h := cotangentAux_nonneg ht hl
    unfold cotangentAux at h
    have hh := nonneg_of_mul_nonneg_right h (exp_pos _)
    unfold cotangentBound
    field_simp
    linarith

/-- For `0 < t < 1`, the smoothing kernel plus `i / (π * t)` has norm at most `kernelWeight t`. -/
private lemma norm_smoothingKernel_add_le {t : ℝ} (ht : 0 < t) (hl : t < 1) :
    ‖smoothingKernel t + ↑(1 / (π * t) : ℝ) * Complex.I‖ ≤ kernelWeight t := by
  obtain ⟨ha, hb⟩ := cotangent_bounds ht hl
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [smoothingKernel, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  linarith [pow_le_pow_left₀ ha hb 2]

/-- For `0 < t < 1`, the smoothing kernel has norm at most `(1 - t) / t * kernelWeight (1 - t)`. -/
private lemma norm_smoothingKernel_le {t : ℝ} (ht : 0 < t) (hl : t < 1) :
    ‖smoothingKernel t‖ ≤ (1 - t) / t * kernelWeight (1 - t) := by
  have h := norm_smoothingKernel_add_le (t := 1 - t) (by linarith) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht) (mul_lt_of_lt_one_right pi_pos hl)
  have h1 : 0 < 1 - t := by linarith
  rw [← abs_of_pos (div_pos h1 ht), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  apply le_of_eq
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [smoothingKernel, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    sub_sub_cancel, mul_one_sub π t, Real.sin_pi_sub, Real.cos_pi_sub]
  field_simp
  ring

/-! ### Powers of the modulus bound -/

/-- For `0 ≤ z`, `(1 - z) * exp (2 * (z + z ^ 3 / 3 + z ^ 5 / 5)) ≤ 1 + z`. -/
private lemma one_sub_mul_exp_le (z : ℝ) (hz : 0 ≤ z) :
    (1 - z) * exp (2 * (z + z ^ 3 / 3 + z ^ 5 / 5)) ≤ 1 + z := by
  let P := fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  let f := fun t => (t - 1) * exp (P t) / (1 + t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (2 * t ^ 6 * exp (P t) / (1 + t) ^ 2) t := by
    have a := hasDerivAt_id' t
    have hp : HasDerivAt P (2 * (1 + t ^ 2 + t ^ 4)) t :=
      (((a.add ((a.pow 3).div_const 3)).add ((a.pow 5).div_const 5)).const_mul 2).congr_deriv
        (by ring)
    exact (((a.sub_const 1).mul hp.exp).div (a.const_add 1) (by positivity)).congr_deriv
      (by simp only [Pi.mul_apply]; ring)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * t ^ 6 * exp (P t) / (1 + t) ^ 2)
      (convex_Ici _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    positivity
  have h : -1 ≤ f z := by
    have he : f 0 = -1 := by simp [f, P]
    rw [← he]; exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  have h' := (le_div_iff₀ (by positivity : 0 < 1 + z)).mp h
  unfold P at h'
  linarith

/-- For `0 ≤ x ≤ 1`, `1 - x ≤ exp (-(x * negLogRatio x))`. -/
private lemma one_sub_le_exp_neg_mul_negLogRatio {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1) :
    1 - x ≤ exp (-(x * negLogRatio x)) := by
  let z := x / (2 - x)
  have hp : 0 < 2 - x := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have h := one_sub_mul_exp_le z hz
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (exp_pos _), show x * negLogRatio x =
      2 * (z + z ^ 3 / 3 + z ^ 5 / 5) by unfold negLogRatio z; ring]
  have h1 : 1 - z = (1 + z) * (1 - x) := by unfold z; field_simp; ring
  rw [h1, mul_assoc] at h
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) (by positivity : 0 < 1 + z)

/-- For `0 ≤ y` and `0 ≤ A`, `1 - y * A ≤ exp (-(y * decayRate y A))`. -/
private lemma one_sub_mul_le_exp_neg_mul_decayRate {y A : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ A) :
    1 - y * A ≤ exp (-(y * decayRate y A)) := by
  by_cases hl : y * A ≤ 1
  · apply (one_sub_le_exp_neg_mul_negLogRatio (mul_nonneg hy ha) hl).trans
    rw [exp_le_exp, neg_le_neg_iff, mul_assoc, decayRate, min_eq_left hl]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hy
  · exact (show 1 - y * A ≤ 0 by linarith).trans (exp_pos _).le

/-- The shape function of the modulus bound is nonnegative on `[0, 1]`. -/
private lemma modulusShape_nonneg {s : ℝ} (hs : 0 ≤ s) (hl : s ≤ 1) : 0 ≤ modulusShape s := by
  unfold modulusShape
  split_ifs with h
  · linarith
  · have := sub_nonneg.mpr hl; positivity

/-- For `1 ≤ ρ`, `0 ≤ u` and `w = (ρ + 1) * u / (2 * π) ≤ 1`, the `k`-th power of the modulus bound
at `ρ` and `u` is at most `exp (-(k * u ^ 2) * R / 2)`, where `R` is the decay rate at `u ^ 2` and
`modulusShape w`. -/
private lemma modulusBound_pow_le {ρ u : ℝ} (hρ : 1 ≤ ρ) (hu : 0 ≤ u) (hw : (ρ + 1) * u ≤ 2 * π)
    (k : ℕ) : modulusBound ρ u ^ k ≤ exp (-(k * u ^ 2) *
      decayRate (u ^ 2) (modulusShape ((ρ + 1) * u / (2 * π))) / 2) := by
  let A := modulusShape ((ρ + 1) * u / (2 * π))
  have hA : 0 ≤ A := modulusShape_nonneg (by positivity) ((div_le_one (by positivity)).mpr hw)
  have hL : decayRate (u ^ 2) A ≤ 1 := min_le_left _ _
  have he : modulusBound ρ u ≤ exp (-(u ^ 2) * decayRate (u ^ 2) A / 2) := by
    rw [modulusBound, ite_eq_left hw]
    apply max_le
    · rw [normalCharFun, exp_le_exp]; nlinarith [mul_le_of_le_one_right (sq_nonneg u) hL]
    · apply Real.sqrt_le_iff.mpr
      refine ⟨(exp_pos _).le, ?_⟩
      rw [sq (exp _), ← exp_add, ← add_div, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero, neg_mul]
      exact one_sub_mul_le_exp_neg_mul_decayRate (sq_nonneg _) hA
  have hv : 0 ≤ modulusBound ρ u := (exp_pos _).le.trans (normalCharFun_le_modulusBound _ _)
  apply (pow_le_pow_left₀ hv he k).trans
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  unfold A
  ring

/-! ### Comparison of the smoothing error with the envelope -/

/-- The characteristic function of the normalized sum of `n` independent variables with a
standardized law `μ` is, at `t`, the `n`-th power of the one of `μ` at `t / √n`. -/
private lemma charFun_normalizedLaw {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (n : ℕ+) (t : ℝ) :
    charFun (normalizedLaw μ n) t = charFun μ ((√(n.val : ℝ))⁻¹ * t) ^ n.val := by
  have h := charFun_inv_sqrt_mul_sum (iidLaw_independent hμ)
    (fun i => (iidLaw_identDistrib hμ i).trans (iidLaw_identDistrib hμ 0).symm)
    (n := n.val) (t := t)
  rw [iidLaw_map_eval hμ] at h
  have hsum : normalizedSum n = fun ω => (√(n.val : ℝ))⁻¹ * ∑ i ∈ Finset.range n.val, ω i := by
    ext ω
    exact div_eq_inv_mul _ _
  rw [normalizedLaw, hsum, h]

/-- The law of the normalized sum of `n` independent variables with a standardized law has a finite
mean. -/
private lemma integrable_id_normalizedLaw {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (n : ℕ+) :
    Integrable id (normalizedLaw μ n) := by
  have := hμ.probability
  apply (integrable_map_measure measurable_id.aestronglyMeasurable
    (normalizedSum_measurable n).aemeasurable).mpr
  have hi (i : ℕ) : Integrable (fun ω : ℕ → ℝ => ω i) (iidLaw μ) :=
    (iidLaw_identDistrib hμ i).integrable_iff.mpr (hμ.third_moment.integrable (by norm_num))
  exact (integrable_finsetSum (Finset.range n.val) (fun i _ => hi i)).div_const _

/-- The `n`-th power of `exp (-(r / √n) ^ 2 / 2)` is `exp (-r ^ 2 / 2)`. -/
private lemma normalCharFun_pow (n : ℕ+) (r : ℝ) :
    normalCharFun ((√(n.val : ℝ))⁻¹ * r) ^ n.val = normalCharFun r := by
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.2
  rw [normalCharFun, normalCharFun, ← Real.exp_nat_mul, mul_pow, inv_pow, Real.sq_sqrt hn.le]
  congr 1
  field_simp

/-- The number `√((ρ * u ^ 3 / 6) ^ 2 + (u ^ 4 / 8) ^ 2)`. -/
private noncomputable def gaussianGap (ρ u : ℝ) : ℝ :=
  √((ρ * u ^ 3 / 6) ^ 2 + (u ^ 4 / 8) ^ 2)

/-- The smaller of the numbers `W * v ^ n + G / (π * t)` and
`W * (n * v ^ (n - 1) * d) + kernelWeight t * G`, where `u = T * t / √n`, `v` is the modulus bound
at `ρ` and `u`, `d` is `gaussianGap ρ u`, `W = (1 - t) / t * kernelWeight (1 - t)` and
`G = exp (-(T * t) ^ 2 / 2)`. -/
private noncomputable def profile (n : ℕ+) (ρ T t : ℝ) : ℝ :=
  let u := (√(n.val : ℝ))⁻¹ * (T * t)
  let v := modulusBound ρ u
  let W := (1 - t) / t * kernelWeight (1 - t)
  min (W * v ^ n.val + normalCharFun (T * t) / (π * t))
    (W * (n.val * v ^ (n.val - 1) * gaussianGap ρ u) + kernelWeight t * normalCharFun (T * t))

/-- Let `μ` be a standardized law with third absolute moment `ρ`, let `|s| = T` and `0 < t < 1`. The
smoothing error at `s` and `t` of the characteristic function of the normalized sum of `n`
independent variables with law `μ` is at most `profile n ρ T t`. -/
private lemma kernelError_le_profile {μ : Measure ℝ} (hμ : IsStandardizedLaw μ) (n : ℕ+) {s T t : ℝ}
    (hs : |s| = T) (ht : 0 < t) (hl : t < 1) :
    kernelError (charFun (normalizedLaw μ n)) s t ≤ profile n (thirdMoment μ) T t := by
  let u := (√(n.val : ℝ))⁻¹ * (s * t)
  let v := modulusBound (thirdMoment μ) |u|
  let z := charFun (normalizedLaw μ n) (s * t)
  have hu : |u| = (√(n.val : ℝ))⁻¹ * (T * t) := by
    unfold u
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√(n.val : ℝ))⁻¹), abs_mul, hs, abs_of_pos ht]
  have hg : normalCharFun (s * t) = normalCharFun (T * t) := by
    simp [normalCharFun, ← hs, mul_pow]
  have hg0 : 0 < normalCharFun (T * t) := exp_pos _
  have hz : ‖charFun μ u‖ ≤ v := norm_charFun_le_modulusBound hμ u
  have hw : ‖(normalCharFun u : ℂ)‖ ≤ v := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < normalCharFun u from exp_pos _),
      show normalCharFun u = normalCharFun |u| by simp [normalCharFun]]
    exact normalCharFun_le_modulusBound _ _
  have hv : 0 ≤ v := (norm_nonneg _).trans hz
  have hz' : ‖z‖ ≤ v ^ n.val := by
    unfold z
    rw [charFun_normalizedLaw hμ, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have he : ‖z - ↑(normalCharFun (T * t))‖ ≤
      n.val * v ^ (n.val - 1) * gaussianGap (thirdMoment μ) |u| := by
    have h := NormedSpace.norm_pow_sub_pow_le (charFun μ u) (normalCharFun u : ℂ) n.val
    rw [← Complex.ofReal_pow, (normalCharFun_pow n (s * t)).trans hg, mul_right_comm] at h
    unfold z
    rw [charFun_normalizedLaw hμ]
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_max_of_le_left (norm_nonneg _)) (max_le hz hw) _) (Nat.cast_nonneg _))
      (norm_charFun_sub_normalCharFun_le hμ u) (norm_nonneg _) (by positivity))
  have hK := norm_smoothingKernel_le ht hl
  have hW := (norm_nonneg _).trans hK
  rw [kernelError, indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, hl⟩), hg, profile, ← hu]
  change ‖smoothingKernel t * z + ↑(normalCharFun (T * t) / (π * t)) * Complex.I‖ ≤ _
  apply le_min
  · apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < normalCharFun (T * t) / (π * t))]
    exact add_le_add_left (mul_le_mul hK hz' (norm_nonneg _) hW) _
  · rw [show smoothingKernel t * z + ↑(normalCharFun (T * t) / (π * t)) * Complex.I =
      smoothingKernel t * (z - ↑(normalCharFun (T * t))) +
        (smoothingKernel t + ↑(1 / (π * t) : ℝ) * Complex.I) * ↑(normalCharFun (T * t)) by
          push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg0]
    exact add_le_add (mul_le_mul hK he (norm_nonneg _) hW)
      (mul_le_mul_of_nonneg_right (norm_smoothingKernel_add_le ht hl) hg0.le)

/-- For `1 ≤ ρ` and `0 ≤ x`, `gaussianGap ρ (x / ρ)` is `x ^ 3 / (6 * ρ ^ 2)` times
`√(1 + (3 * x / (4 * ρ ^ 2)) ^ 2)`. -/
private lemma gaussianGap_inv_mul {ρ x : ℝ} (hρ : 1 ≤ ρ) (hx : 0 ≤ x) :
    gaussianGap ρ (ρ⁻¹ * x) = ρ⁻¹ ^ 2 * x ^ 3 / 6 * √(1 + (3 * ρ⁻¹ ^ 2 * x / 4) ^ 2) := by
  have hp : 0 < ρ := by linarith
  rw [gaussianGap, ← Real.sqrt_sq (show 0 ≤ ρ⁻¹ ^ 2 * x ^ 3 / 6 by positivity),
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

/-- For `1 ≤ ρ`, `0 < t < 1` and `T = π * √n / ρ`, the number `profile n ρ T t` is at most the
envelope at `√n / ρ`, `1 / ρ` and `t`. -/
private lemma profile_le_envelope (n : ℕ+) (ρ : ℝ) (hρ : 1 ≤ ρ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    profile n ρ (π * √(n.val : ℝ) / ρ) t ≤ envelope (√(n.val : ℝ) / ρ) ρ⁻¹ t := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.2
  have hp : 0 < ρ := by linarith
  have hl : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have hs : 0 < t := ht.1
  have hh : 0 < 1 - t := sub_pos.mpr ht.2
  let x := π * t
  let m := √(n.val : ℝ) / ρ
  have hx : 0 < x := by unfold x; positivity
  have he : (ρ + 1) * (ρ⁻¹ * x) / (2 * π) = (1 + ρ⁻¹) * t / 2 := by unfold x; field_simp
  have hc : (ρ + 1) * (ρ⁻¹ * x) ≤ 2 * π := by
    rw [← div_le_one (show 0 < 2 * π by positivity), he]
    nlinarith [ht.2]
  let R := decayRate ((ρ⁻¹ * x) ^ 2) (modulusShape ((1 + ρ⁻¹) * t / 2))
  have hm : m ^ 2 = (n.val : ℝ) * ρ⁻¹ ^ 2 := by
    rw [show m = _ / ρ from rfl, div_pow, Real.sq_sqrt hn.le]; ring
  have ha := modulusBound_pow_le hρ (by positivity) hc n.val
  have hb := modulusBound_pow_le hρ (by positivity) hc (n.val - 1)
  have hsub : 1 ≤ n.val := n.2
  rw [he, show (n.val : ℝ) * (ρ⁻¹ * x) ^ 2 = (m * x) ^ 2 by rw [mul_pow, mul_pow m, hm]; ring] at ha
  rw [he, Nat.cast_sub hsub, Nat.cast_one,
    show ((n.val : ℝ) - 1) * (ρ⁻¹ * x) ^ 2 = (m ^ 2 - ρ⁻¹ ^ 2) * x ^ 2 by rw [hm]; ring,
    ← neg_mul] at hb
  have hb' : modulusBound ρ (ρ⁻¹ * x) ^ (n.val - 1) ≤ exp (-(m ^ 2 - ρ⁻¹ ^ 2) * x ^ 2 * R / 2) := hb
  have h1 : 0 ≤ kernelWeight (1 - t) := sqrt_nonneg _
  have h2 : 0 ≤ gaussianGap ρ (ρ⁻¹ * x) := sqrt_nonneg _
  unfold profile envelope
  dsimp only
  rw [show π * √(n.val : ℝ) / ρ * t = m * x by unfold m x; ring,
    show (√(n.val : ℝ))⁻¹ * (m * x) = ρ⁻¹ * x by unfold m; field_simp]
  apply min_le_min
  · exact add_le_add_left (mul_le_mul_of_nonneg_left ha (by positivity)) _
  · apply add_le_add_left
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg n.val)) h2)
      (by positivity : 0 ≤ (1 - t) / t * kernelWeight (1 - t))).trans
    rw [gaussianGap_inv_mul hρ hx.le, hm]
    apply le_of_eq
    unfold R x
    field_simp

/-! ### From the envelope to the Kolmogorov error -/

/-- The number `exp (T ^ 2 / 2) / π * exp (-T ^ 2 * t)`. -/
private noncomputable def tailMajorant (T t : ℝ) : ℝ := exp (T ^ 2 / 2) / π * exp (-(T ^ 2) * t)

/-- For `1 ≤ t`, `exp (-(T * t) ^ 2 / 2) / (π * t)` is at most `tailMajorant T t`. -/
private lemma normalCharFun_div_le_tailMajorant (T t : ℝ) (ht : 1 ≤ t) :
    normalCharFun (T * t) / (π * t) ≤ tailMajorant T t := by
  have h : 0 < t := by linarith
  have hg : 0 < normalCharFun (T * t) := exp_pos _
  apply le_trans (b := normalCharFun (T * t) / π)
  · exact div_le_div_of_nonneg_left hg.le pi_pos (le_mul_of_one_le_right pi_pos.le ht)
  rw [tailMajorant, div_mul_eq_mul_div, ← exp_add, normalCharFun]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  apply exp_le_exp.mpr
  nlinarith [sq_nonneg (T * t - T)]

/-- For `0 < T`, the function `tailMajorant T` is integrable on `[1, ∞)`, with integral
`exp (-T ^ 2 / 2) / (π * T ^ 2)`. -/
private lemma integral_tailMajorant {T : ℝ} (hT : 0 < T) : IntegrableOn (tailMajorant T) (Ici 1) ∧
      (∫ t in Ici 1, tailMajorant T t) = normalCharFun T / (π * T ^ 2) := by
  have h : -(T ^ 2) < 0 := neg_neg_of_pos (by positivity)
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi h 1).const_mul _
  · unfold tailMajorant
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi h, mul_one,
      normalCharFun, show -(T ^ 2) / 2 = T ^ 2 / 2 + -(T ^ 2) by ring, exp_add]
    ring

/-- **Kolmogorov error from an integral bound for the envelope.** Let $\mu$ be a probability measure
on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute moment $\rho$, and let $n$ be
a positive integer. If the envelope has the integral bound at $m = \sqrt{n}/\rho$ and $l = 1/\rho$,
then
$$\sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)| \le \frac{0.5129\,\rho}{\sqrt{n}},$$
where $F_n$ is the distribution function of $(X_1 + \dots + X_n)/\sqrt{n}$ for independent random
variables $X_1, \dots, X_n$ with law $\mu$, and $\Phi$ is the standard normal distribution function.
-/
theorem kolmogorovError_le_of_hasIntegralBound {μ : Measure ℝ} (hμ : IsStandardizedLaw μ)
    (n : ℕ+) (h : HasIntegralBound (√(n.val : ℝ) / thirdMoment μ) (thirdMoment μ)⁻¹) :
    kolmogorovError μ n ≤ 5129 / 10000 * thirdMoment μ / √(n.val : ℝ) := by
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.2
  have hρ := one_le_thirdMoment hμ
  let T := π * √(n.val : ℝ) / thirdMoment μ
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨E, hi, hb, he⟩ := h
  rw [← mul_div_assoc, div_div_eq_mul_div] at he
  obtain ⟨hi', he'⟩ := integral_tailMajorant hT
  let F (t : ℝ) := if t < 1 then E t else tailMajorant T t
  have hF : EqOn F E (Ioo 0 1) := fun t h => ite_eq_left h.2
  have hF' : EqOn F (tailMajorant T) (Ici 1) := fun t h => ite_eq_right (not_lt.mpr h)
  have hFi := (integrableOn_congr_fun hF measurableSet_Ioo).mpr hi
  have hFi' := (integrableOn_congr_fun hF' measurableSet_Ici).mpr hi'
  have hu := Ioo_union_Ici_eq_Ioi (show (0 : ℝ) < 1 by norm_num)
  have := normalizedLaw_probability hμ n
  refine (error_le_iff μ n _).mpr fun x => (abs_cdf_sub_normalCDF_le
    (integrable_id_normalizedLaw hμ n) hT (E := F) (hu ▸ hFi.union hFi') ?_ x).trans ?_
  · intro s hs t ht
    rcases lt_or_ge t 1 with hl | hl
    · rw [hF ⟨ht, hl⟩]
      exact ((kernelError_le_profile hμ n hs ht hl).trans
        (profile_le_envelope n _ hρ ⟨ht, hl⟩)).trans (hb t ⟨ht, hl⟩)
    · have hg : normalCharFun (s * t) = normalCharFun (T * t) := by
        simp [normalCharFun, ← hs, mul_pow]
      have hg0 : 0 < normalCharFun (T * t) := exp_pos _
      rw [hF' hl, kernelError,
        indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h => not_lt.mpr hl h.2), zero_mul,
        zero_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, hg, abs_of_pos (by positivity)]
      exact normalCharFun_div_le_tailMajorant T t hl
  · have hd : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
      disjoint_left.mpr fun t h h' => (not_lt.mpr h') h.2
    rw [← hu, setIntegral_union hd measurableSet_Ici hFi hFi',
      setIntegral_congr_fun measurableSet_Ioo hF, setIntegral_congr_fun measurableSet_Ici hF', he']
    exact he

end MathlibExt.Probability.BerryEsseenUpperBound
