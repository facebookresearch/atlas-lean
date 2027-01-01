/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import CSLibExt.MachineLearning.VerifiableRewards.BinaryRewardTilt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Rewards 0 and 1 with a KL penalty to a reference law: the exact update has 0, 1 or 2 fixed points

With rewards $0$ and $1$ and a KL penalty to a reference law, the exact update with
group-normalized advantages moves the success probability by an explicit map $h$ with $2$, $1$ or
$0$ fixed points. Let the answers form a finite set, with reward $1$ on a set $R$ of right answers
and $0$ elsewhere, let $\pi_{\mathrm{ref}}$ be a reference law with success probability
$p_{\mathrm{ref}} = \pi_{\mathrm{ref}}(R) \in (0, 1)$, and let $\beta > 0$. At a current success
probability $p \in (0, 1)$, the group-normalized advantage is the reward minus its mean $p$,
divided by its standard deviation $\sqrt{p(1-p)}$. The exact update is the law that maximizes the
expected advantage minus $\beta$ times the Kullback–Leibler divergence to the reference law. Its
success probability is $h(p)$, with

$$h(p) = \sigma\bigl(\operatorname{logit} p_{\mathrm{ref}} + 1/(\beta\sqrt{p(1-p)})\bigr),$$

where $\sigma(t) = 1/(1 + e^{-t})$ and $\operatorname{logit} p = \log(p/(1-p))$. The fixed points
of $h$ in $(0, 1)$ are the solutions of $g(p) = \operatorname{logit} p_{\mathrm{ref}}$, with
$g(p) = \operatorname{logit} p - 1/(\beta\sqrt{p(1-p)})$. The function $g$ increases strictly up
to $p_{\max} = (1 + \beta/\sqrt{1+\beta^2})/2$ and decreases strictly after it, so $h$ has $2$,
$1$ or $0$ fixed points as $\operatorname{logit} p_{\mathrm{ref}}$ is below, at or above
$2\operatorname{arsinh}\beta - 2\sqrt{1+\beta^2}/\beta$.

* `success`, `normalizedAdvantage`, `penalizedObjective`, `penalizedStep`: the success probability
  of a law, the advantage at success probability $p$, the objective and the exact update.
* `successMap`, `fixedPointGap`: the maps $h$ and $g$.
* `penalized_step`: for $0 < p_{\mathrm{ref}} < 1$, the exact update is the only maximizer of the
  objective, and its success probability is $h(p)$.
* `fixedPointGap_shape`: $g$ increases strictly on $(0, p_{\max}]$, decreases strictly on
  $[p_{\max}, 1)$, has the value $2\operatorname{arsinh}\beta - 2\sqrt{1+\beta^2}/\beta$ at
  $p_{\max}$ and tends to $-\infty$ at $0$ and at $1$.
* `fixed_points`: the fixed points of $h$ and the side of the diagonal through $g$, and the
  $2$, $1$ or $0$ fixed points.

## Conventions

$\log$ is the natural logarithm, a quotient by $0$ is $0$ and $\sqrt{t} = 0$ for $t < 0$; the
formula for the success probability of the update then holds for every real $p$. The
Kullback–Leibler divergence is Mathlib's, with value $\infty$ when the law charges an answer that
the reference law does not charge.

## References

* Y. Mroueh, *Reinforcement learning with verifiable rewards: GRPO's effective loss, dynamics, and
  success amplification*, preprint, 2025.
* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and
  D. Guo, *DeepSeekMath: Pushing the limits of mathematical reasoning in open language models*,
  arXiv:2402.03300, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.NormalizedRewardWithPenalty

open Real Filter Topology Set

/-- **Logit.** For real $p$, $\operatorname{logit} p = \log(p/(1-p))$, the inverse of the
logistic function $\sigma$ on $(0, 1)$.

Source: introduced here, as notation. -/
noncomputable def logit (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- **The success map.** For reals $p_{\mathrm{ref}}$, $\beta$ and $p$,

$$h(p) = \sigma\bigl(\operatorname{logit} p_{\mathrm{ref}} + 1/(\beta\sqrt{p(1-p)})\bigr).$$

Source: Y. Mroueh, *Reinforcement learning with verifiable rewards: GRPO's effective loss,
dynamics, and success amplification*, preprint, 2025, in substance, with the standard deviation
smoothed by a constant. -/
noncomputable def successMap (pref β p : ℝ) : ℝ :=
  sigmoid (logit pref + 1 / (β * √(p * (1 - p))))

/-- **The fixed-point gap.** For reals $\beta$ and $p$,
$g(p) = \operatorname{logit} p - 1/(\beta\sqrt{p(1-p)})$; on $(0, 1)$, $h(p) = p$ exactly when
$g(p) = \operatorname{logit} p_{\mathrm{ref}}$.

Source: introduced here, as notation. -/
noncomputable def fixedPointGap (β p : ℝ) : ℝ := logit p - 1 / (β * √(p * (1 - p)))

-- The logit of a sigmoid.
private theorem logit_sigmoid (x : ℝ) : logit (sigmoid x) = x := by
  rw [logit, ← sigmoid_neg, sigmoid_div_sigmoid_neg, Real.log_exp]

-- The sigmoid of a logit, on `(0, 1)`.
private theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : sigmoid (logit p) = p := by
  have h1 : 0 < 1 - p := by linarith
  rw [logit, sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hp0 h1)]
  field_simp
  ring

-- The logit increases strictly on `(0, 1)`.
private theorem logit_lt_logit {p q : ℝ} (hp0 : 0 < p) (hq1 : q < 1) (hpq : p < q) :
    logit p < logit q := by
  by_contra h
  have := sigmoid_le (not_lt.1 h)
  rw [sigmoid_logit hp0 (by linarith), sigmoid_logit (by linarith) hq1] at this
  linarith

-- On `(0, 1)`, `1/(β √(p(1-p))) = (2/β) cosh(logit p / 2)`.
private theorem inv_sqrt_eq {β p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 / (β * √(p * (1 - p))) = 2 / β * cosh (logit p / 2) := by
  set x := logit p
  have hc := cosh_pos (x / 2)
  have hs : p * (1 - p) = (1 / (2 * cosh (x / 2))) ^ 2 := by
    rw [← sigmoid_logit hp0 hp1]
    set a := exp (x / 2) with ha
    have ha0 : 0 < a := exp_pos _
    have e1 : exp x = a ^ 2 := by rw [ha, ← exp_nat_mul]; ring_nf
    have e3 : cosh (x / 2) = (a + a⁻¹) / 2 := by rw [cosh_eq, ← ha, exp_neg]
    rw [← sigmoid_neg, sigmoid_def, sigmoid_def, neg_neg, exp_neg, e1, e3]
    field_simp
    ring
  rw [hs, Real.sqrt_sq (by positivity)]
  field_simp

-- The gap in logit coordinates, `x - (2/β) cosh(x/2)`.
private noncomputable def gapL (β x : ℝ) : ℝ := x - 2 / β * cosh (x / 2)

-- The success map and the gap in logit coordinates.
private theorem successMap_eq {pref β p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    successMap pref β p = sigmoid (logit pref + 2 / β * cosh (logit p / 2)) ∧
      fixedPointGap β p = gapL β (logit p) := by
  rw [successMap, fixedPointGap, inv_sqrt_eq hp0 hp1, gapL]
  exact ⟨rfl, rfl⟩

-- The gap is continuous in the logit `x`.
private theorem continuous_gapL (β : ℝ) : Continuous (gapL β) := by
  unfold gapL; fun_prop

-- The derivative of the gap is `1 - sinh(x/2)/β`; it vanishes at `2 arsinh β`.
private theorem gapL_monotone {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (gapL β) (Iic (2 * arsinh β)) ∧ StrictAntiOn (gapL β) (Ici (2 * arsinh β)) := by
  have hd : ∀ x, deriv (gapL β) x = 1 - sinh (x / 2) / β := fun x => by
    have h := ((Real.hasDerivAt_cosh (x / 2)).comp x ((hasDerivAt_id x).div_const 2)).const_mul
      (2 / β)
    refine HasDerivAt.deriv ?_
    convert (hasDerivAt_id x).sub h using 1
    · funext y; simp [gapL]
    · ring
  have hs := sinh_arsinh β
  refine ⟨strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_gapL β).continuousOn
    fun x hx => ?_, strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_gapL β).continuousOn
    fun x hx => ?_⟩
  · rw [interior_Iic, mem_Iio] at hx
    rw [hd, sub_pos, div_lt_one hβ]
    calc sinh (x / 2) < sinh (arsinh β) := sinh_lt_sinh.2 (by linarith)
      _ = β := hs
  · rw [interior_Ici, mem_Ioi] at hx
    rw [hd, sub_neg, one_lt_div hβ]
    calc β = sinh (arsinh β) := hs.symm
      _ < sinh (x / 2) := sinh_lt_sinh.2 (by linarith)

-- The value of the gap at its maximum, `x = 2 arsinh β`.
private theorem gapL_max (β : ℝ) :
    gapL β (2 * arsinh β) = 2 * arsinh β - 2 * √(1 + β ^ 2) / β := by
  rw [gapL, show 2 * arsinh β / 2 = arsinh β by ring, cosh_arsinh]; ring

-- The gap tends to `-∞` as the logit tends to `-∞` and to `∞`.
private theorem tendsto_gapL {β : ℝ} (hβ : 0 < β) :
    Tendsto (gapL β) atBot atBot ∧ Tendsto (gapL β) atTop atBot := by
  refine ⟨tendsto_atBot_mono (fun x => ?_) tendsto_id, tendsto_atBot_mono' atTop
    (eventually_atTop.2 ⟨16 * β, fun x hx => ?_⟩) tendsto_neg_atTop_atBot⟩
  · have : 0 < 2 / β * cosh (x / 2) := by have := cosh_pos (x / 2); positivity
    simp only [gapL, id]; linarith
  · have h1 := quadratic_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith)
    have h2 : exp (x / 2) / 2 ≤ cosh (x / 2) := by
      rw [cosh_eq]; have := exp_pos (-(x / 2)); linarith
    have h4 : x ^ 2 / (8 * β) ≤ 2 / β * cosh (x / 2) := by
      rw [div_le_iff₀ (by positivity), show 2 / β * cosh (x / 2) * (8 * β) = 16 * cosh (x / 2)
        by field_simp; ring]
      nlinarith
    have h5 : 2 * x ≤ x ^ 2 / (8 * β) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    simp only [gapL]; linarith

-- `p_max = σ(2 arsinh β)`.
private theorem pmax_eq {β : ℝ} (hβ : 0 < β) :
    sigmoid (2 * arsinh β) = (1 + β / √(1 + β ^ 2)) / 2 := by
  have hc : 0 < √(1 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hc2 : √(1 + β ^ 2) ^ 2 = 1 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < β + √(1 + β ^ 2) := by linarith
  rw [sigmoid_def, exp_neg, show 2 * arsinh β = arsinh β + arsinh β by ring, exp_add,
    exp_arsinh]
  field_simp
  linear_combination (β + √(1 + β ^ 2)) * hc2

-- The logit tends to `-∞` at `0` and to `∞` at `1`.
private theorem tendsto_logit : Tendsto logit (𝓝[>] 0) atBot ∧ Tendsto logit (𝓝[<] 1) atTop := by
  have hI0 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  have hI1 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT (by norm_num)
  have c0 : ContinuousAt (fun p : ℝ => p / (1 - p)) 0 :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have c1 : ContinuousAt (fun p : ℝ => (1 - p) / p) 1 :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id (by norm_num)
  have h0 : Tendsto (fun p : ℝ => p / (1 - p)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using c0.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [hI0] with p hp; exact div_pos hp.1 (by linarith [hp.2]))
  have h1 : Tendsto (fun p : ℝ => (1 - p) / p) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using c1.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [hI1] with p hp; exact div_pos (by linarith [hp.2]) hp.1)
  refine ⟨tendsto_log_nhdsGT_zero.comp h0,
    (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h1)).congr' ?_⟩
  filter_upwards [hI1] with p hp
  simp only [Function.comp_apply, logit]
  rw [← Real.log_inv, inv_div]

/-- **Shape of the fixed-point gap.** Let $\beta > 0$ and
$p_{\max} = (1 + \beta/\sqrt{1+\beta^2})/2$. Then $1/2 < p_{\max} < 1$; the gap $g$ increases
strictly on $(0, p_{\max}]$ and decreases strictly on $[p_{\max}, 1)$; its value at $p_{\max}$ is
$2\operatorname{arsinh}\beta - 2\sqrt{1+\beta^2}/\beta$; and $g(p) \to -\infty$ as $p \to 0$ from
above and as $p \to 1$ from below.

Source: derived here. -/
theorem fixedPointGap_shape {β : ℝ} (hβ : 0 < β) :
    1 / 2 < (1 + β / √(1 + β ^ 2)) / 2 ∧ (1 + β / √(1 + β ^ 2)) / 2 < 1 ∧
    StrictMonoOn (fixedPointGap β) (Ioc 0 ((1 + β / √(1 + β ^ 2)) / 2)) ∧
    StrictAntiOn (fixedPointGap β) (Ico ((1 + β / √(1 + β ^ 2)) / 2) 1) ∧
    fixedPointGap β ((1 + β / √(1 + β ^ 2)) / 2) = 2 * arsinh β - 2 * √(1 + β ^ 2) / β ∧
    Tendsto (fixedPointGap β) (𝓝[>] 0) atBot ∧ Tendsto (fixedPointGap β) (𝓝[<] 1) atBot := by
  rw [← pmax_eq hβ]
  set a := 2 * arsinh β with ha
  have ha0 : 0 < a := by rw [ha]; have := arsinh_pos_iff.2 hβ; linarith
  have hm0 : 1 / 2 < sigmoid a := by
    rw [show (1 : ℝ) / 2 = sigmoid 0 by rw [sigmoid_zero]; norm_num]; exact sigmoid_lt ha0
  have hm1 := sigmoid_lt_one a
  have hla : logit (sigmoid a) = a := logit_sigmoid a
  -- the logit of a point of `(0, p_max]` is at most `a`, of `[p_max, 1)` at least `a`
  have hle : ∀ p, 0 < p → p ≤ sigmoid a → logit p ≤ a := fun p hp h =>
    h.lt_or_eq.elim (fun h => (logit_lt_logit hp hm1 h).le.trans_eq hla) (fun h => by rw [h, hla])
  have hge : ∀ p, sigmoid a ≤ p → p < 1 → a ≤ logit p := fun p h hp =>
    h.lt_or_eq.elim (fun h => hla.symm.trans_le (logit_lt_logit (sigmoid_pos a) hp h).le)
      (fun h => by rw [← h, hla])
  have hg : ∀ p ∈ Ioo (0 : ℝ) 1, fixedPointGap β p = gapL β (logit p) :=
    fun p hp => (successMap_eq (pref := 0) hp.1 hp.2).2
  refine ⟨hm0, hm1, fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_, ?_, ?_, ?_⟩
  · have hq1 : q < 1 := lt_of_le_of_lt hq.2 hm1
    rw [hg p ⟨hp.1, by linarith⟩, hg q ⟨by linarith [hp.1], hq1⟩]
    exact (gapL_monotone hβ).1 (hle p hp.1 hp.2) (hle q (by linarith [hp.1]) hq.2)
      (logit_lt_logit hp.1 hq1 hpq)
  · have hp0 : 0 < p := by linarith [hp.1, sigmoid_pos a]
    rw [hg p ⟨hp0, hp.2⟩, hg q ⟨by linarith, hq.2⟩]
    exact (gapL_monotone hβ).2 (hge p hp.1 hp.2) (hge q hq.1 hq.2) (logit_lt_logit hp0 hq.2 hpq)
  · rw [hg _ ⟨sigmoid_pos a, hm1⟩, hla, ha, gapL_max]
  · refine ((tendsto_gapL hβ).1.comp tendsto_logit.1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    exact (hg p hp).symm
  · refine ((tendsto_gapL hβ).2.comp tendsto_logit.2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
    exact (hg p hp).symm

-- The fixed points in `(0, 1)` are the sigmoids of the roots of the gap.
private theorem mem_fixed_iff {pref β p : ℝ} :
    p ∈ {q ∈ Ioo (0 : ℝ) 1 | successMap pref β q = q} ↔
      ∃ x, gapL β x = logit pref ∧ sigmoid x = p := by
  have key : ∀ x, successMap pref β (sigmoid x) = sigmoid x ↔ gapL β x = logit pref := by
    intro x
    rw [(successMap_eq (sigmoid_pos x) (sigmoid_lt_one x)).1, sigmoid_inj, logit_sigmoid, gapL]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hp, hfix⟩
    refine ⟨logit p, ?_, sigmoid_logit hp.1 hp.2⟩
    rw [← key, sigmoid_logit hp.1 hp.2]; exact hfix
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨sigmoid_pos x, sigmoid_lt_one x⟩, (key x).2 hx⟩

/-- **The fixed points of the success map: $2$, $1$ or $0$.** Let $\beta > 0$, $p_{\mathrm{ref}}$
real, $L = \operatorname{logit} p_{\mathrm{ref}}$, $p_{\max} = (1 + \beta/\sqrt{1+\beta^2})/2$ and
$M = 2\operatorname{arsinh}\beta - 2\sqrt{1+\beta^2}/\beta$. For $p \in (0, 1)$, $h(p) = p$
exactly when $g(p) = L$, and $p < h(p)$ exactly when $g(p) < L$. The fixed points of $h$ in
$(0, 1)$ are $2$ points $p_- < p_{\max} < p_+$ when $L < M$, the point $p_{\max}$ alone when
$L = M$, and none when $L > M$.

Source: derived here; Y. Mroueh, *Reinforcement learning with verifiable rewards: GRPO's
effective loss, dynamics, and success amplification*, preprint, 2025, studies the fixed points of
the smoothed map. -/
theorem fixed_points {pref β : ℝ} (hβ : 0 < β) :
    (∀ p ∈ Ioo (0 : ℝ) 1, (successMap pref β p = p ↔ fixedPointGap β p = logit pref) ∧
      (p < successMap pref β p ↔ fixedPointGap β p < logit pref)) ∧
    (logit pref < 2 * arsinh β - 2 * √(1 + β ^ 2) / β → ∃ pl pu, 0 < pl ∧
      pl < (1 + β / √(1 + β ^ 2)) / 2 ∧ (1 + β / √(1 + β ^ 2)) / 2 < pu ∧ pu < 1 ∧
      {p ∈ Ioo (0 : ℝ) 1 | successMap pref β p = p} = {pl, pu}) ∧
    (logit pref = 2 * arsinh β - 2 * √(1 + β ^ 2) / β →
      {p ∈ Ioo (0 : ℝ) 1 | successMap pref β p = p} = {(1 + β / √(1 + β ^ 2)) / 2}) ∧
    (2 * arsinh β - 2 * √(1 + β ^ 2) / β < logit pref →
      {p ∈ Ioo (0 : ℝ) 1 | successMap pref β p = p} = ∅) := by
  rw [← pmax_eq hβ, ← gapL_max]
  set a := 2 * arsinh β
  set L := logit pref
  obtain ⟨hmono, hanti⟩ := gapL_monotone hβ
  have hmax : ∀ x, gapL β x ≤ gapL β a := fun x => (le_total x a).elim
    (fun h => hmono.monotoneOn h (mem_Iic.2 le_rfl) h)
    (fun h => hanti.antitoneOn (mem_Ici.2 le_rfl) h h)
  refine ⟨fun p hp => ?_, fun hL => ?_, fun hL => ?_, fun hL => ?_⟩
  · obtain ⟨h1, h2⟩ := successMap_eq (pref := pref) (β := β) hp.1 hp.2
    rw [h1, h2, gapL]
    have hs := sigmoid_logit hp.1 hp.2
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · have := congrArg logit h; rw [logit_sigmoid] at this; linarith
    · rw [show logit pref + 2 / β * cosh (logit p / 2) = logit p by linarith, hs]
    · conv_lhs => rw [← hs]
      rw [sigmoid_lt_iff, logit_sigmoid]
      constructor <;> intro h <;> linarith
  · -- a root on each side of `a`, by the intermediate value theorem
    obtain ⟨x₁, hx₁⟩ := ((tendsto_gapL hβ).1.eventually (eventually_lt_atBot L)).and
      (eventually_le_atBot a) |>.exists
    obtain ⟨x₂, hx₂⟩ := ((tendsto_gapL hβ).2.eventually (eventually_lt_atBot L)).and
      (eventually_ge_atTop a) |>.exists
    obtain ⟨xl, hxl, rl⟩ := intermediate_value_Icc hx₁.2 (continuous_gapL β).continuousOn
      ⟨hx₁.1.le, hL.le⟩
    obtain ⟨xu, hxu, ru⟩ := intermediate_value_Icc' hx₂.2 (continuous_gapL β).continuousOn
      ⟨hx₂.1.le, hL.le⟩
    have hl : xl < a := lt_of_le_of_ne hxl.2 (by rintro rfl; linarith)
    have hu : a < xu := lt_of_le_of_ne hxu.1 (by rintro rfl; linarith)
    refine ⟨sigmoid xl, sigmoid xu, sigmoid_pos _, sigmoid_lt hl, sigmoid_lt hu,
      sigmoid_lt_one _, Set.ext fun p => ?_⟩
    rw [mem_fixed_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases le_total x a with h | h
      · exact Or.inl (congrArg sigmoid (hmono.injOn h hl.le (hx.trans rl.symm)))
      · exact Or.inr (congrArg sigmoid (hanti.injOn h hu.le (hx.trans ru.symm)))
    · rintro (rfl | rfl)
      exacts [⟨xl, rl, rfl⟩, ⟨xu, ru, rfl⟩]
  · refine Set.ext fun p => ?_
    rw [mem_fixed_iff, mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hp⟩ => hp ▸ congrArg sigmoid ?_, fun hp => ⟨a, hL.symm, hp.symm⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hmono (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h]
    · linarith [hanti (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h]
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨x, hx, -⟩ := mem_fixed_iff.1 hp
    linarith [hmax x]

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Success probability.** For a set $R$ of right answers and a law $\mu$ on a finite set of
answers, $\mu(R) = \sum_{y \in R} \mu(y)$, the expected reward for rewards $1$ on $R$ and $0$
elsewhere.

Source: introduced here, as notation. -/
noncomputable def success (R : Finset Y) (μ : PMF Y) : ℝ := ∑ y ∈ R, (μ y).toReal

/-- **Group-normalized advantage.** For a set $R$ of right answers and a real $p$, the reward
$1_R(y)$ minus $p$, divided by $\sqrt{p(1-p)}$: for $p \in (0, 1)$ the success probability of
the current law, the reward minus its mean, divided by its standard deviation.

Source: Z. Shao et al., *DeepSeekMath*, arXiv:2402.03300, 2024, §4.1, with the population mean
and standard deviation in place of those of a group of samples. -/
noncomputable def normalizedAdvantage (R : Finset Y) (p : ℝ) (y : Y) : ℝ :=
  ((if y ∈ R then 1 else 0) - p) / √(p * (1 - p))

/-- **The objective with a KL penalty to the reference law.** For a law $\delta$ on the answers,
$\mathbb{E}_\delta[A_p] - \beta\,\mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}})$, with $A_p$ the
group-normalized advantage at $p$, in $[-\infty, \infty)$.

Source: the KL-regularized reward objective with the group-normalized advantage as reward,
Y. Mroueh, preprint, 2025, in substance. -/
noncomputable def penalizedObjective [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (R : Finset Y) (πref : PMF Y) (β p : ℝ) (δ : PMF Y) : EReal :=
  KLRegularizedReward.promptObjective (fun z : Unit × Y => normalizedAdvantage R p z.2)
    (fun _ => πref) β () δ

/-- **The exact update.** The law $\pi_{\mathrm{ref}}(y)\,e^{A_p(y)/\beta}/Z$ on the answers, with
$Z$ the normalizing sum; it maximizes the objective with a KL penalty to the reference law.

Source: the maximizer of the KL-regularized reward objective, here with the group-normalized
advantage as reward, Y. Mroueh, preprint, 2025, in substance. -/
noncomputable def penalizedStep (R : Finset Y) (πref : PMF Y) (β p : ℝ) : PMF Y :=
  KLRegularizedReward.optimalPolicy (fun z : Unit × Y => normalizedAdvantage R p z.2)
    (fun _ => πref) β ()

/-- **The exact update with a KL penalty to the reference law has success probability $h(p)$.**
Let $R$ be the right answers in a finite set of answers, $\pi_{\mathrm{ref}}$ a law with success
probability $p_{\mathrm{ref}} \in (0, 1)$, $\beta > 0$ and $p$ real. The update is the only law
that maximizes $\mathbb{E}_\delta[A_p] - \beta\,\mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}})$
over all laws $\delta$, and its success probability is

$$\sigma\bigl(\operatorname{logit} p_{\mathrm{ref}} + 1/(\beta\sqrt{p(1-p)})\bigr).$$

The update is the tilted optimum of the reward $1_R$ with coefficient $\beta\sqrt{p(1-p)}$, so
the odds of success are multiplied by $e^{1/(\beta\sqrt{p(1-p)})}$.

Source: Y. Mroueh, *Reinforcement learning with verifiable rewards: GRPO's effective loss,
dynamics, and success amplification*, preprint, 2025, in substance, with the standard deviation
smoothed by a constant; derived here: the formula with the exact standard deviation. -/
theorem penalized_step [MeasurableSpace Y] [MeasurableSingletonClass Y] (R : Finset Y)
    (πref : PMF Y) {β : ℝ} (hβ : 0 < β) (p : ℝ)
    (hr0 : 0 < success R πref) (hr1 : success R πref < 1) :
    (∀ δ : PMF Y, penalizedObjective R πref β p δ ≤
        penalizedObjective R πref β p (penalizedStep R πref β p) ∧
      (penalizedObjective R πref β p δ = penalizedObjective R πref β p (penalizedStep R πref β p)
        ↔ δ = penalizedStep R πref β p)) ∧
    success R (penalizedStep R πref β p) = successMap (success R πref) β p := by
  refine ⟨fun δ => ?_, ?_⟩
  · have hstep := (KLRegularizedReward.promptObjective_eq_iff
      (fun z : Unit × Y => normalizedAdvantage R p z.2) (fun _ => πref) hβ ()
      (penalizedStep R πref β p)).2 rfl
    unfold penalizedObjective
    rw [hstep]
    exact ⟨KLRegularizedReward.promptObjective_le _ _ hβ () δ,
      KLRegularizedReward.promptObjective_eq_iff _ _ hβ () δ⟩
  -- the update is the tilted optimum of the reward `1_R` with coefficient `β √(p(1-p))`
  set s := √(p * (1 - p))
  set rb : Unit × Y → ℝ := fun z => if z.2 ∈ R then 1 else 0
  have hr : ∀ z, rb z = 0 ∨ rb z = 1 := fun z => by simp only [rb]; split_ifs <;> simp
  have hstep : penalizedStep R πref β p =
      KLRegularizedReward.optimalPolicy rb (fun _ => πref) (β * s) () := by
    have h := KLRegularizedReward.optimalPolicy_eq_of_rewardSetoid
      (r := fun z : Unit × Y => normalizedAdvantage R p z.2) (r' := fun z => rb z / s)
      (rewardSetoid_apply.2 ⟨fun _ => -p / s, fun x y => by
        simp only [normalizedAdvantage, rb]; ring⟩) (fun _ => πref) β
    rw [penalizedStep, h]
    simp only [KLRegularizedReward.optimalPolicy, KLRegularizedReward.partitionFunction, div_div,
      mul_comm s β]
  -- success probabilities as probabilities of the set where the reward is `1`
  have hsucc : ∀ μ : PMF Y, success R μ = (μ.toOuterMeasure {y | rb ((), y) = 1}).toReal := by
    intro μ
    have hset : {y | rb ((), y) = 1} = (R : Set Y) := by ext y; simp [rb]
    rw [hset, PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum fun y _ => μ.apply_ne_top y]
    rfl
  have h := VerifiableRewards.success_optimalPolicy hr (fun _ => πref) (β * s) ()
  rw [← hsucc, ← hsucc, ← hstep] at h
  set q := success R πref
  have h1q : 0 < 1 - q := by linarith
  have he := exp_pos (1 / (β * s))
  rw [h, successMap, sigmoid_def, neg_add, exp_add, exp_neg (1 / (β * s)), logit, ← log_inv,
    exp_log (by positivity), inv_div]
  have hd : 0 < q * exp (1 / (β * s)) + 1 - q := by nlinarith [mul_pos hr0 he]
  field_simp
  ring

end Cslib.MachineLearning.NormalizedRewardWithPenalty
