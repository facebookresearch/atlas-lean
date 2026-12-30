/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Tactic

/-!
# Two groups of raters with opposite tastes and one Bradley–Terry reward

Raters with different tastes compare answers, and one Bradley–Terry reward is fitted to their pooled
preferences. When does the fit reverse the ranking by mean utility? With two groups of weights $w$
and $1 - w$, $0 < w < 1$, and utility gaps $d_A > 0$ and $d_B$ between two answers, the fit prefers
the first answer although its mean utility is lower exactly when
$\tanh(-d_B/2)/\tanh(d_A/2) < w/(1 - w) < -d_B/d_A$, and for $d_A > 0 > d_B$ such a weight exists
exactly when the group against the first answer feels more strongly, $d_A < -d_B$. When the second
group's utilities are $-l$ times the first group's, with $l > 1$ and $1 < w/(1 - w) < l$, the fit
follows the larger group against the mean utility exactly on the pairs whose gap $d > 0$ exceeds a
threshold; for $l = 3$ and $w = 2/3$ the threshold is $2 \log \varphi$, with $\varphi$ the golden
ratio.

* `sigmoid_mix_sub_half`: for all real $w$, $d_A$, $d_B$,
  $w\,\sigma(d_A) + (1 - w)\,\sigma(d_B) - 1/2 = (w \tanh(d_A/2) + (1 - w)\tanh(d_B/2))/2$.
* `reversal_iff`: for $0 < w < 1$ and $d_A > 0$, the pooled preference exceeds $1/2$ while the mean
  utility gap is negative exactly when $\tanh(-d_B/2)/\tanh(d_A/2) < w/(1 - w) < -d_B/d_A$.
* `exists_reversal_iff`: for $d_A > 0 > d_B$, such a weight $w \in (0, 1)$ exists exactly when
  $d_A < -d_B$.
* `opposite_tastes_threshold`: with opposite tastes, $p(d) = w\,\sigma(d) + (1 - w)\,\sigma(-l d)$
  and $m(d) = w d - (1 - w) l d$, for $l > 1$, $0 < w < 1$ and $1 < w/(1 - w) < l$, there is
  $d_0 > 0$ with $p(d_0) = 1/2$, and for every $d > 0$ the pooled preference exceeds $1/2$ exactly
  when $d > d_0$, is below $1/2$ exactly when $d < d_0$, and the mean utility gap is negative.
* `opposite_tastes_no_reversal`: with the same $p$ and $m$, for $l > 1$, $0 < w < 1$ and $d > 0$, if
  $w/(1 - w) \le 1$ then $p(d) < 1/2$ and $m(d) < 0$, and if $l \le w/(1 - w)$ then $p(d) > 1/2$ and
  $m(d) \ge 0$.
* `intensity_cap`: for $0 < w < 1$ and every $d_A$, if $w\,\sigma(d_A) > 1/2$ the pooled preference
  exceeds $1/2$ for every $d_B$; as $d_B \to -\infty$ the fitted reward difference tends to
  $\log(w\,\sigma(d_A)/(1 - w\,\sigma(d_A)))$ and the mean utility gap to $-\infty$.

## References

A. Siththaranjan, C. Laidlaw and D. Hadfield-Menell, *Distributional Preference Learning:
Understanding and Accounting for Hidden Context in RLHF*, ICLR 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.OppositeTasteRaters

open Real Filter Topology Set

-- The logistic function minus one half is half the hyperbolic tangent of half the argument.
private lemma sigmoid_sub_half (x : ℝ) : sigmoid x - 1 / 2 = tanh (x / 2) / 2 := by
  rw [Real.tanh_half_eq, sigmoid_def]
  have h := exp_pos (-x)
  field_simp
  ring

-- The hyperbolic tangent is positive at positive points.
private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.2 hx) (cosh_pos x)

-- The derivative of the hyperbolic tangent.
private lemma hasDerivAt_tanh' (s : ℝ) : HasDerivAt tanh (1 / cosh s ^ 2) s := by
  have h := (hasDerivAt_sinh s).div (hasDerivAt_cosh s) (cosh_pos s).ne'
  have he : sinh / cosh = tanh := funext fun t => (tanh_eq_sinh_div_cosh t).symm
  rw [he] at h
  convert h using 1
  rw [← cosh_sq_sub_sinh_sq s]
  ring

-- The derivative of the logarithm of the hyperbolic tangent.
private lemma hasDerivAt_log_tanh {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => log (tanh t)) (2 / sinh (2 * s)) s := by
  have ht := hasDerivAt_tanh' s
  convert ht.log (tanh_pos_of_pos hs).ne' using 1
  rw [tanh_eq_sinh_div_cosh, sinh_two_mul]
  have h1 := (sinh_pos_iff.2 hs).ne'
  have h2 := (cosh_pos s).ne'
  field_simp

-- `μ sinh t < sinh (μ t)` for `μ > 1` and `t > 0`.
private lemma mul_sinh_lt_sinh_mul {μ t : ℝ} (hμ : 1 < μ) (ht : 0 < t) :
    μ * sinh t < sinh (μ * t) := by
  have hmono : StrictMonoOn (fun u => sinh (μ * u) - μ * sinh u) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu => ?_
    rw [interior_Ici] at hu
    have hu0 : 0 < u := hu
    have hd : HasDerivAt (fun u => sinh (μ * u) - μ * sinh u)
        (cosh (μ * u) * μ - μ * cosh u) u := by
      have h1 := ((hasDerivAt_id' u).const_mul μ).sinh
      have h2 := (hasDerivAt_sinh u).const_mul μ
      convert h1.sub h2 using 1
      ring
    rw [hd.deriv]
    have hc : cosh u < cosh (μ * u) := by
      rw [cosh_lt_cosh, abs_of_pos hu0, abs_of_pos (by nlinarith : 0 < μ * u)]
      nlinarith
    nlinarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
  simpa using this

-- `tanh x / x` is strictly decreasing on the positive reals.
private lemma strictAntiOn_tanh_div : StrictAntiOn (fun x => tanh x / x) (Ioi 0) := by
  have hlog : StrictAntiOn (fun x => log (tanh x) - log x) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => ?_) fun x hx => ?_
    · exact ((hasDerivAt_log_tanh (mem_Ioi.1 hx)).continuousAt.sub
        (continuousAt_log (ne_of_gt (mem_Ioi.1 hx)))).continuousWithinAt
    · rw [interior_Ioi] at hx
      have hx0 : 0 < x := hx
      have hd : HasDerivAt (fun x => log (tanh x) - log x) (2 / sinh (2 * x) - x⁻¹) x :=
        (hasDerivAt_log_tanh hx0).sub (hasDerivAt_log hx0.ne')
      rw [hd.deriv]
      have h2 : 2 * x < sinh (2 * x) := self_lt_sinh_iff.2 (by linarith)
      have hpos : 0 < sinh (2 * x) := sinh_pos_iff.2 (by linarith)
      rw [sub_neg, ← one_div, div_lt_div_iff₀ hpos hx0]
      linarith
  intro x hx y hy hxy
  have h := hlog hx hy hxy
  have htx := tanh_pos_of_pos (mem_Ioi.1 hx)
  have hty := tanh_pos_of_pos (mem_Ioi.1 hy)
  simp only at h ⊢
  rw [← log_div htx.ne' (ne_of_gt (mem_Ioi.1 hx)), ← log_div hty.ne' (ne_of_gt (mem_Ioi.1 hy))]
    at h
  exact (log_lt_log_iff (div_pos hty (mem_Ioi.1 hy)) (div_pos htx (mem_Ioi.1 hx))).1 h

-- `tanh (l s) / tanh s` is strictly decreasing on the positive reals for `l > 1`.
private lemma strictAntiOn_tanh_ratio {l : ℝ} (hl : 1 < l) :
    StrictAntiOn (fun s => tanh (l * s) / tanh s) (Ioi 0) := by
  have hl0 : 0 < l := by linarith
  have hd : ∀ s, 0 < s → HasDerivAt (fun t => log (tanh (l * t)) - log (tanh t))
      (2 / sinh (2 * (l * s)) * l - 2 / sinh (2 * s)) s := fun s hs =>
    ((hasDerivAt_log_tanh (mul_pos hl0 hs)).comp s ((hasDerivAt_id s).const_mul l) |>.congr_deriv
      (by simp)).sub (hasDerivAt_log_tanh hs)
  have hlog : StrictAntiOn (fun t => log (tanh (l * t)) - log (tanh t)) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioi] at hs
    have hs0 : 0 < s := hs
    rw [(hd s hs0).deriv]
    have h2s : 0 < 2 * s := by linarith [hs0]
    have hineq := mul_sinh_lt_sinh_mul hl h2s
    have hp1 : 0 < sinh (2 * s) := sinh_pos_iff.2 h2s
    have hp2 : 0 < sinh (2 * (l * s)) := sinh_pos_iff.2 (by nlinarith)
    rw [show 2 * (l * s) = l * (2 * s) by ring] at hp2 ⊢
    rw [sub_neg, div_mul_eq_mul_div, div_lt_div_iff₀ hp2 hp1]
    nlinarith
  intro x hx y hy hxy
  have h := hlog hx hy hxy
  have hx0 := mem_Ioi.1 hx
  have hy0 := mem_Ioi.1 hy
  have h1 := tanh_pos_of_pos (mul_pos hl0 hx0)
  have h2 := tanh_pos_of_pos hx0
  have h3 := tanh_pos_of_pos (mul_pos hl0 hy0)
  have h4 := tanh_pos_of_pos hy0
  simp only at h
  rw [← log_div h1.ne' h2.ne', ← log_div h3.ne' h4.ne'] at h
  exact (log_lt_log_iff (div_pos h3 h4) (div_pos h1 h2)).1 h

-- The hyperbolic tangent as a function of `exp (-2 x)`.
private lemma tanh_eq_exp (x : ℝ) : tanh x = (1 - exp (-(2 * x))) / (1 + exp (-(2 * x))) := by
  have h := Real.tanh_half_eq (2 * x)
  rwa [mul_div_cancel_left₀ x two_ne_zero] at h

-- The hyperbolic tangent is strictly increasing.
private lemma tanh_lt_tanh_of_lt {x y : ℝ} (h : x < y) : tanh x < tanh y := by
  rw [tanh_eq_exp, tanh_eq_exp]
  have hx := exp_pos (-(2 * x))
  have hy := exp_pos (-(2 * y))
  have hxy : exp (-(2 * y)) < exp (-(2 * x)) := exp_lt_exp.2 (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The pooled preference minus one half is a weighted sum of hyperbolic tangents.** Two groups of
raters, of weights $w$ and $1 - w$, compare two answers. Each group follows a Bradley–Terry model
with its own utilities: it prefers the first answer with probability $\sigma(d)$, where $d$ is its
utility gap, the utility of the first answer minus that of the second, and
$\sigma(t) = 1/(1 + e^{-t})$. Let $d_A$ and $d_B$ be the gaps of the two groups,
$p = w\,\sigma(d_A) + (1 - w)\,\sigma(d_B)$ the pooled preference for the first answer and
$m = w\, d_A + (1 - w)\, d_B$ the mean utility gap. A Bradley–Terry model fitted to the pooled
preference of the two answers gives them the reward difference $\log(p/(1 - p))$, which has the sign
of $p - 1/2$. For all real numbers $w$, $d_A$ and $d_B$,

$$p - \frac{1}{2} = \frac{w \tanh(d_A/2) + (1 - w) \tanh(d_B/2)}{2}.$$

So the fit prefers the first answer exactly when $w \tanh(d_A/2) + (1 - w) \tanh(d_B/2) > 0$, while
the mean utility prefers it exactly when $w\, d_A + (1 - w)\, d_B > 0$.

Source: derived here. -/
theorem sigmoid_mix_sub_half (w dA dB : ℝ) :
    w * sigmoid dA + (1 - w) * sigmoid dB - 1 / 2 =
      (w * tanh (dA / 2) + (1 - w) * tanh (dB / 2)) / 2 := by
  have h1 := sigmoid_sub_half dA
  have h2 := sigmoid_sub_half dB
  linear_combination w * h1 + (1 - w) * h2

/-- **When the fit prefers the first answer although its mean utility is lower.** Two groups of
raters, of weights $w$ and $1 - w$, compare two answers. Each group follows a Bradley–Terry model
with its own utilities: it prefers the first answer with probability $\sigma(d)$, where $d$ is its
utility gap, the utility of the first answer minus that of the second, and
$\sigma(t) = 1/(1 + e^{-t})$. Let $d_A$ and $d_B$ be the gaps of the two groups,
$p = w\,\sigma(d_A) + (1 - w)\,\sigma(d_B)$ the pooled preference for the first answer and
$m = w\, d_A + (1 - w)\, d_B$ the mean utility gap. A Bradley–Terry model fitted to the pooled
preference of the two answers gives them the reward difference $\log(p/(1 - p))$, which has the sign
of $p - 1/2$. Let $0 < w < 1$ and $d_A > 0$. Then $p > 1/2$ and $m < 0$, that is, the fit prefers
the first answer although its mean utility is lower, exactly when

$$\frac{\tanh(-d_B/2)}{\tanh(d_A/2)} < \frac{w}{1 - w} < \frac{-d_B}{d_A}.$$

Source: derived here; that a Bradley–Terry fit to preferences with hidden context can disagree with
the mean utility is, in substance, in A. Siththaranjan, C. Laidlaw and D. Hadfield-Menell,
*Distributional Preference Learning: Understanding and Accounting for Hidden Context in RLHF*, ICLR
2024, who show that such a fit aggregates like a Borda count. -/
theorem reversal_iff {w dA dB : ℝ} (hw : w ∈ Ioo 0 1) (hA : 0 < dA) :
    (1 / 2 < w * sigmoid dA + (1 - w) * sigmoid dB ∧ w * dA + (1 - w) * dB < 0) ↔
      tanh (-dB / 2) / tanh (dA / 2) < w / (1 - w) ∧ w / (1 - w) < -dB / dA := by
  obtain ⟨hw0, hw1⟩ := hw
  have h1w : 0 < 1 - w := by linarith
  have htA := tanh_pos_of_pos (by linarith : 0 < dA / 2)
  have hneg : tanh (dB / 2) = -tanh (-dB / 2) := by rw [neg_div, tanh_neg, neg_neg]
  have hmix := sigmoid_mix_sub_half w dA dB
  rw [hneg] at hmix
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨?_, ?_⟩
    · rw [div_lt_div_iff₀ htA h1w]
      nlinarith
    · rw [div_lt_div_iff₀ h1w hA]
      nlinarith
  · rintro ⟨hp, hm⟩
    rw [div_lt_div_iff₀ htA h1w] at hp
    rw [div_lt_div_iff₀ h1w hA] at hm
    exact ⟨by nlinarith, by nlinarith⟩

/-- **A weight that reverses the ranking exists exactly when the other group feels more strongly.**
Two groups of raters, of weights $w$ and $1 - w$, compare two answers. Each group follows a
Bradley–Terry model with its own utilities: it prefers the first answer with probability
$\sigma(d)$, where $d$ is its utility gap, the utility of the first answer minus that of the second,
and $\sigma(t) = 1/(1 + e^{-t})$. Let $d_A$ and $d_B$ be the gaps of the two groups,
$p = w\,\sigma(d_A) + (1 - w)\,\sigma(d_B)$ the pooled preference for the first answer and
$m = w\, d_A + (1 - w)\, d_B$ the mean utility gap. A Bradley–Terry model fitted to the pooled
preference of the two answers gives them the reward difference $\log(p/(1 - p))$, which has the sign
of $p - 1/2$. Let $d_A > 0 > d_B$: the first group prefers the first answer and the second group the
second. Some weight $w \in (0, 1)$ makes the fit prefer the first answer although its mean utility
is lower exactly when $d_A < -d_B$.

Source: derived here; that a Bradley–Terry fit to preferences with hidden context can disagree with
the mean utility is, in substance, in A. Siththaranjan, C. Laidlaw and D. Hadfield-Menell,
*Distributional Preference Learning: Understanding and Accounting for Hidden Context in RLHF*, ICLR
2024, who show that such a fit aggregates like a Borda count. -/
theorem exists_reversal_iff {dA dB : ℝ} (hA : 0 < dA) (hB : dB < 0) :
    (∃ w ∈ Ioo (0 : ℝ) 1,
      1 / 2 < w * sigmoid dA + (1 - w) * sigmoid dB ∧ w * dA + (1 - w) * dB < 0) ↔
        dA < -dB := by
  have ha2 : 0 < dA / 2 := by linarith
  have hb2 : 0 < -dB / 2 := by linarith
  have htA := tanh_pos_of_pos ha2
  have htB := tanh_pos_of_pos hb2
  -- the interval of weights is nonempty exactly when `dA < -dB`
  have key : tanh (-dB / 2) / tanh (dA / 2) < -dB / dA ↔ dA < -dB := by
    have hk : tanh (-dB / 2) / (-dB / 2) < tanh (dA / 2) / (dA / 2) ↔ dA / 2 < -dB / 2 :=
      StrictAntiOn.lt_iff_gt strictAntiOn_tanh_div (mem_Ioi.2 hb2) (mem_Ioi.2 ha2)
    rw [div_lt_div_iff₀ htA hA]
    rw [div_lt_div_iff₀ hb2 ha2] at hk
    constructor
    · intro h
      have : tanh (-dB / 2) * (dA / 2) < tanh (dA / 2) * (-dB / 2) := by nlinarith
      linarith [hk.1 this]
    · intro h
      have := hk.2 (by linarith)
      nlinarith
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨h1, h2⟩ := (reversal_iff hw hA).1 h
    exact key.1 (h1.trans h2)
  · intro h
    have hlt := key.2 h
    set ρ := (tanh (-dB / 2) / tanh (dA / 2) + -dB / dA) / 2 with hρdef
    have hq1 : 0 < tanh (-dB / 2) / tanh (dA / 2) := div_pos htB htA
    have hq2 : 0 < -dB / dA := div_pos (by linarith) hA
    have hρ0 : 0 < ρ := by rw [hρdef]; linarith
    refine ⟨ρ / (1 + ρ), ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
    have hρw : ρ / (1 + ρ) / (1 - ρ / (1 + ρ)) = ρ := by
      field_simp
      ring
    refine (reversal_iff ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩ hA).2 ?_
    rw [hρw, hρdef]
    exact ⟨by linarith, by linarith⟩

-- The pooled preference for opposite tastes, minus one half.
private lemma mix_opposite (w l d : ℝ) :
    w * sigmoid d + (1 - w) * sigmoid (-(l * d)) - 1 / 2 =
      (w * tanh (d / 2) - (1 - w) * tanh (l * (d / 2))) / 2 := by
  rw [sigmoid_mix_sub_half, show -(l * d) / 2 = -(l * (d / 2)) by ring, tanh_neg]
  ring

-- `tanh x / x` tends to `1` as `x` tends to `0` from the right.
private lemma tendsto_tanh_div : Tendsto (fun x => tanh x / x) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_tanh' 0).tendsto_slope_zero_right
  simp only [zero_add, tanh_zero, sub_zero, cosh_zero, one_pow, div_one, smul_eq_mul] at h
  exact h.congr fun x => by rw [inv_mul_eq_div]

-- The ratio `tanh (l s) / tanh s` tends to `l` as `s` tends to `0` from the right.
private lemma tendsto_tanh_ratio {l : ℝ} (hl0 : 0 < l) :
    Tendsto (fun s => tanh (l * s) / tanh s) (𝓝[>] 0) (𝓝 l) := by
  have hmul : Tendsto (fun s => l * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs =>
      mul_pos hl0 hs⟩
    have : Tendsto (fun s => l * s) (𝓝 0) (𝓝 (l * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_const_nhds (x := l)).mul (tendsto_tanh_div.comp hmul)).div tendsto_tanh_div
    one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  have hs0 : 0 < s := hs
  change l * (tanh (l * s) / (l * s)) / (tanh s / s) = tanh (l * s) / tanh s
  have ht := (tanh_pos_of_pos hs0).ne'
  field_simp

/-- **With opposite tastes, the fit follows the majority against the mean utility exactly on the
pairs with a large gap.** Two groups of raters, of weights $w$ and $1 - w$, compare two answers,
each through a Bradley–Terry model with its own utilities, and their tastes are opposite: the
utilities of the second group are $-l$ times those of the first, with $l > 1$. For a pair whose
utility gap for the first group is $d$, the pooled preference for the first answer is
$p(d) = w\,\sigma(d) + (1 - w)\,\sigma(-l d)$, with $\sigma(t) = 1/(1 + e^{-t})$, and the mean
utility gap is $m(d) = w\, d - (1 - w)\, l d$. A Bradley–Terry model fitted to the pooled preference
prefers the first answer exactly when $p(d) > 1/2$. Let $0 < w < 1$ with $1 < w/(1 - w) < l$. Then
there is a gap $d_0 > 0$ with $p(d_0) = 1/2$ such that, for every $d > 0$, $p(d) > 1/2$ exactly when
$d > d_0$, $p(d) < 1/2$ exactly when $d < d_0$, and $m(d) < 0$. On the pairs with a gap above $d_0$
the fit prefers the answer of the larger group, the first, although the mean utility prefers the
second.

Source: derived here. -/
theorem opposite_tastes_threshold {w l : ℝ} (hl : 1 < l) (hw : w ∈ Ioo 0 1)
    (h1 : 1 < w / (1 - w)) (h2 : w / (1 - w) < l) :
    ∃ d₀, 0 < d₀ ∧ w * sigmoid d₀ + (1 - w) * sigmoid (-(l * d₀)) = 1 / 2 ∧
      ∀ d, 0 < d → (1 / 2 < w * sigmoid d + (1 - w) * sigmoid (-(l * d)) ↔ d₀ < d) ∧
        (w * sigmoid d + (1 - w) * sigmoid (-(l * d)) < 1 / 2 ↔ d < d₀) ∧
        w * d + (1 - w) * (-(l * d)) < 0 := by
  obtain ⟨hw0, hw1⟩ := hw
  have h1w : 0 < 1 - w := by linarith
  have hl0 : 0 < l := by linarith
  set ρ := w / (1 - w) with hρ
  set g : ℝ → ℝ := fun s => tanh (l * s) / tanh s with hg
  have hanti : StrictAntiOn g (Ioi 0) := strictAntiOn_tanh_ratio hl
  -- the pooled preference against one half, through `g`
  have hcmp : ∀ s, 0 < s →
      (0 < w * tanh s - (1 - w) * tanh (l * s) ↔ g s < ρ) ∧
      (w * tanh s - (1 - w) * tanh (l * s) < 0 ↔ ρ < g s) ∧
      (w * tanh s - (1 - w) * tanh (l * s) = 0 ↔ g s = ρ) := by
    intro s hs
    have ht := tanh_pos_of_pos hs
    simp only [hg, hρ]
    rw [div_lt_div_iff₀ ht h1w, div_lt_div_iff₀ h1w ht, div_eq_div_iff ht.ne' h1w.ne']
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith,
      fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  -- a small half-gap where `g` is above `ρ`
  obtain ⟨s₁, hgs₁, hs₁⟩ :=
    (((tendsto_tanh_ratio hl0).eventually (lt_mem_nhds h2)).and self_mem_nhdsWithin).exists
  -- a large half-gap where `g` is below `ρ`
  set s₂ := log (2 * (ρ + 1) / (ρ - 1)) / 2 with hs₂
  have hρ1 : 0 < ρ - 1 := by linarith
  have hq : 1 < 2 * (ρ + 1) / (ρ - 1) := by rw [one_lt_div hρ1]; linarith
  have hs₂0 : 0 < s₂ := by rw [hs₂]; exact div_pos (log_pos hq) two_pos
  have hgs₂ : g s₂ < ρ := by
    have he : exp (-(2 * s₂)) = (ρ - 1) / (2 * (ρ + 1)) := by
      rw [hs₂, show 2 * (log (2 * (ρ + 1) / (ρ - 1)) / 2) = log (2 * (ρ + 1) / (ρ - 1)) by ring,
        exp_neg, exp_log (by linarith), inv_div]
    have ht := tanh_pos_of_pos hs₂0
    have htl := tanh_lt_one (l * s₂)
    have htanh : tanh s₂ = (1 - (ρ - 1) / (2 * (ρ + 1))) / (1 + (ρ - 1) / (2 * (ρ + 1))) := by
      rw [tanh_eq_exp, he]
    have hlt : 1 / tanh s₂ < ρ := by
      rw [htanh, one_div_div, div_lt_iff₀ (by
        have : (ρ - 1) / (2 * (ρ + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith)]
      field_simp
      nlinarith
    calc g s₂ = tanh (l * s₂) / tanh s₂ := rfl
      _ < 1 / tanh s₂ := div_lt_div_of_pos_right htl ht
      _ < ρ := hlt
  -- the crossing
  have hs₁₂ : s₁ ≤ s₂ := by
    by_contra h
    push Not at h
    have := hanti (mem_Ioi.2 hs₂0) (mem_Ioi.2 (lt_trans hs₂0 h)) h
    linarith
  have hcont : ContinuousOn g (Icc s₁ s₂) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hs₁ hs.1
    exact (((hasDerivAt_tanh' (l * s)).continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt).div (hasDerivAt_tanh' s).continuousAt
      (tanh_pos_of_pos hs0).ne').continuousWithinAt
  obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc' hs₁₂ hcont ⟨hgs₂.le, hgs₁.le⟩
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le hs₁ hs₀.1
  refine ⟨2 * s₀, by linarith, ?_, fun d hd => ?_⟩
  · have := mix_opposite w l (2 * s₀)
    rw [mul_div_cancel_left₀ s₀ two_ne_zero, ((hcmp s₀ hs₀0).2.2).2 hgs₀, zero_div] at this
    linarith
  · have hd2 : 0 < d / 2 := by linarith
    have hmix := mix_opposite w l d
    obtain ⟨hgt, hlt, -⟩ := hcmp (d / 2) hd2
    have hA := hanti.lt_iff_gt (mem_Ioi.2 hd2) (mem_Ioi.2 hs₀0)
    have hB := hanti.lt_iff_gt (mem_Ioi.2 hs₀0) (mem_Ioi.2 hd2)
    rw [hgs₀] at hA hB
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have := hA.1 (hgt.1 (by linarith))
        linarith
      · intro h
        have := hgt.2 (hA.2 (by linarith))
        linarith
    · constructor
      · intro h
        have := hB.1 (hlt.1 (by linarith))
        linarith
      · intro h
        have := hlt.2 (hB.2 (by linarith))
        linarith
    · have : w < (1 - w) * l := by rwa [hρ, div_lt_iff₀ h1w, mul_comm] at h2
      nlinarith

/-- **With opposite tastes and a weight ratio outside $(1, l)$, the fit never prefers the answer of
lower mean utility.** Two groups of raters, of weights $w$ and $1 - w$, compare two answers, each
through a Bradley–Terry model with its own utilities, and their tastes are opposite: the utilities
of the second group are $-l$ times those of the first, with $l > 1$. For a pair whose utility gap
for the first group is $d$, the pooled preference for the first answer is
$p(d) = w\,\sigma(d) + (1 - w)\,\sigma(-l d)$, with $\sigma(t) = 1/(1 + e^{-t})$, and the mean
utility gap is $m(d) = w\, d - (1 - w)\, l d$. A Bradley–Terry model fitted to the pooled preference
prefers the first answer exactly when $p(d) > 1/2$. Let $0 < w < 1$ and $d > 0$. If
$w/(1 - w) \le 1$, then $p(d) < 1/2$ and $m(d) < 0$: both prefer the second answer. If
$l \le w/(1 - w)$, then $p(d) > 1/2$ and $m(d) \ge 0$: the fit prefers the first answer and the mean
utility does not prefer the second.

Source: derived here. -/
theorem opposite_tastes_no_reversal {w l : ℝ} (hl : 1 < l) (hw : w ∈ Ioo 0 1) {d : ℝ}
    (hd : 0 < d) :
    (w / (1 - w) ≤ 1 → w * sigmoid d + (1 - w) * sigmoid (-(l * d)) < 1 / 2 ∧
        w * d + (1 - w) * (-(l * d)) < 0) ∧
    (l ≤ w / (1 - w) → 1 / 2 < w * sigmoid d + (1 - w) * sigmoid (-(l * d)) ∧
        0 ≤ w * d + (1 - w) * (-(l * d))) := by
  obtain ⟨hw0, hw1⟩ := hw
  have h1w : 0 < 1 - w := by linarith
  have hl0 : 0 < l := by linarith
  have hd2 : 0 < d / 2 := by linarith
  have hls : d / 2 < l * (d / 2) := by nlinarith
  have ht := tanh_pos_of_pos hd2
  have hmix := mix_opposite w l d
  -- `tanh (l s)` lies strictly between `tanh s` and `l tanh s`
  have hlow : tanh (d / 2) < tanh (l * (d / 2)) := tanh_lt_tanh_of_lt hls
  have hup : tanh (l * (d / 2)) < l * tanh (d / 2) := by
    have h := strictAntiOn_tanh_div (mem_Ioi.2 hd2) (mem_Ioi.2 (hd2.trans hls)) hls
    simp only at h
    rw [div_lt_div_iff₀ (by positivity) hd2] at h
    nlinarith
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [div_le_one h1w] at h
    nlinarith
  · rw [div_le_one h1w] at h
    nlinarith
  · rw [le_div_iff₀ h1w] at h
    nlinarith
  · rw [le_div_iff₀ h1w] at h
    nlinarith

/-- **However strongly the minority feels, it cannot reverse a clear majority.** Two groups of
raters, of weights $w$ and $1 - w$, compare two answers. Each group follows a Bradley–Terry model
with its own utilities: it prefers the first answer with probability $\sigma(d)$, where $d$ is its
utility gap, the utility of the first answer minus that of the second, and
$\sigma(t) = 1/(1 + e^{-t})$. Let $d_A$ and $d_B$ be the gaps of the two groups,
$p = w\,\sigma(d_A) + (1 - w)\,\sigma(d_B)$ the pooled preference for the first answer and
$m = w\, d_A + (1 - w)\, d_B$ the mean utility gap. A Bradley–Terry model fitted to the pooled
preference of the two answers gives them the reward difference $\log(p/(1 - p))$, which has the sign
of $p - 1/2$. Let $0 < w < 1$ and fix $d_A$. If $w\,\sigma(d_A) > 1/2$, the fit prefers the first
answer for every $d_B$. As $d_B \to -\infty$, the fitted reward difference $\log(p/(1 - p))$ tends
to the finite limit $\log(w\,\sigma(d_A)/(1 - w\,\sigma(d_A)))$, while the mean utility gap $m$
tends to $-\infty$.

Source: derived here. -/
theorem intensity_cap {w : ℝ} (hw : w ∈ Ioo 0 1) (dA : ℝ) :
    (1 / 2 < w * sigmoid dA → ∀ dB, 1 / 2 < w * sigmoid dA + (1 - w) * sigmoid dB) ∧
    Tendsto (fun dB => log ((w * sigmoid dA + (1 - w) * sigmoid dB) /
        (1 - (w * sigmoid dA + (1 - w) * sigmoid dB)))) atBot
      (𝓝 (log (w * sigmoid dA / (1 - w * sigmoid dA)))) ∧
    Tendsto (fun dB => w * dA + (1 - w) * dB) atBot atBot := by
  obtain ⟨hw0, hw1⟩ := hw
  have h1w : 0 < 1 - w := by linarith
  have hσ := sigmoid_pos dA
  have hσ1 := sigmoid_lt_one dA
  have hx0 : 0 < w * sigmoid dA := mul_pos hw0 hσ
  have hx1 : w * sigmoid dA < 1 := by nlinarith
  refine ⟨fun h dB => ?_, ?_, ?_⟩
  · have := mul_pos h1w (sigmoid_pos dB)
    linarith
  · have hp : Tendsto (fun dB => w * sigmoid dA + (1 - w) * sigmoid dB) atBot
        (𝓝 (w * sigmoid dA)) := by
      have h := (tendsto_const_nhds (x := w * sigmoid dA)).add
        (tendsto_sigmoid_atBot.const_mul (1 - w))
      simpa using h
    have hc : ContinuousAt (fun x : ℝ => log (x / (1 - x))) (w * sigmoid dA) :=
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by
        change 1 - w * sigmoid dA ≠ 0; linarith)).log
        (div_pos hx0 (by change 0 < 1 - w * sigmoid dA; linarith)).ne'
    exact hc.tendsto.comp hp
  · exact tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot h1w)

end Cslib.MachineLearning.OppositeTasteRaters
