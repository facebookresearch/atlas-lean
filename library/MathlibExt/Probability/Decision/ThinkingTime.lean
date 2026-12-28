/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Layercake
import MathlibExt.Analysis.ScalarCalculus
import MathlibExt.Analysis.SpecialFunctions.Exp.ExpNeg
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# How long to think about a question

More thinking makes a right answer more likely, with less and less gain, and time costs. How long
should one think, about which questions, and what is it worth to know at once when the answer is
right? Here a question is solved at a random time, exponential with rate $a > 0$ given the
question, so that it is solved within the time $t \ge 0$ with probability $1 - e^{-at}$. A right
answer is worth $w > 0$, a wrong or missing answer is worth $0$, and a unit of time costs $c > 0$.
The rate is known, the time is drawn once for each question, and work can stop at any time; with a
check, the solver sees at once when the answer is right.

* `fixedValue`: the value $w(1 - e^{-at}) - ct$ of answering after a fixed time $t$.
* `bestTime`: the time $t^* = \max(0, \log(wa/c)/a)$.
* `checkedValue`: the number $C(t) = (w - c/a)(1 - e^{-at})$; for $a > 0$, $t \ge 0$ and a
  solution time with the exponential law of rate $a$, it is the mean value of stopping at the
  solution or at the time $t$.
* `totalValue`: the number $\sum_j w_j (1 - e^{-a_j t_j})$; for $a_j > 0$ and $t_j \ge 0$, it is
  the mean total value of the times $t_j$ spent on several questions.
* `best_fixed_time`: for $w, a, c > 0$, $t^*$ is the only best fixed time $t \ge 0$; its value is
  $w - c/a - (c/a)\log(wa/c)$ if $wa \ge c$ and $0$ if $wa \le c$.
* `until_solved`: for a solution time with the exponential law of rate $a > 0$ and real $w$,
  $c$, the mean time spent is $(1 - e^{-at})/a$ and the mean value is $(w - c/a)(1 - e^{-at})$
  when one stops at the solution or at the time $t \ge 0$; never stopping before the solution has
  the mean value $w - c/a$.
* `check_worth`: for $a > 0$ and real $w$, $c$: if $wa > c$, then $C(t) < w - c/a$ for every $t$
  and $C(t) \to w - c/a$ as $t \to \infty$; if $wa \le c$, then $C(t) \le 0$ for every $t \ge 0$
  and $w - c/a \le 0$; for $w, c > 0$, the best value with the check minus the best value without
  it is $c\,t^*$.
* `time_and_difficulty`: for $w, c > 0$, $t^*$ as a function of the rate $a > 0$ is $0$ up to
  $c/w$, strictly increasing up to $ec/w$, where it takes its largest value $w/(ec)$, and then
  strictly decreasing to the limit $0$.
* `time_budget`: for a nonempty finite set of questions with values $w_j > 0$ and rates
  $a_j > 0$ and a total time $B > 0$, there is exactly one $\lambda > 0$ for which the times
  $t_j = \max(0, \log(w_j a_j/\lambda)/a_j)$ add up to $B$; they are the only best split of $B$,
  every question with positive time has the marginal value $\lambda$, $\lambda$ decreases as $B$
  grows, and a small enough $B$ goes to a question with the largest $w_j a_j$ if only one has it.

**Reading.** For $w, a, c > 0$ and a solution time exponential with rate $a$ given the question,
very hard questions ($a \le c/w$) deserve no time, very easy ones (a large $a$ with $w$ and $c$
fixed) deserve little, and the longest time, $w/(ec)$, goes to the rate $a = ec/w$. For $a > 0$, a
solution time with the exponential law of rate $a$ and a check that tells at once when the answer is
right, among the rules that stop at the solution or at a fixed time, whichever comes first, and the
rule that stops only at the solution, the last one is the only best when $wa > c$: every fixed time
gives less, and the values tend to its value $w - c/a$ as the time grows. Not starting is best when
$wa \le c$, and the only best when $wa < c$; for $wa = c$ every one of these rules has the mean
value $0$. For $w, a, c > 0$ with $wa \ge c$, the check is worth exactly $c\,t^*$, the cost of the
time spent without it; for $w, a, c > 0$ with $wa \le c$, both best values are $0$. For a nonempty
finite set of questions with known $w_j, a_j > 0$ and a total time $B > 0$, the split with the
largest mean total value gives each question its best fixed time with the price $\lambda$ in place
of $c$, where $\lambda$ is the common marginal value of time; when one question alone has the
largest $w_j a_j$, a small enough total goes to it alone.

**Not claimed:** other laws of the solution time, unknown rates, a wrong answer that costs
something, checks with errors, and rules that use other information than the check.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §5.5.3 (not read; unverified).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.
  (1971), §I.3 (not read; unverified).
* B. O. Koopman, *The theory of search. III. The optimum distribution of searching effort*,
  Operations Research 5 (1957), 613–626 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace MathlibExt.Probability.Decision.ThinkingTime

/-- **The value of answering after a fixed time.** For real numbers $w$, $a$, $c$ and $t$, $$V(t) =
w\,(1 - e^{-at}) - c\,t.$$ For $a > 0$ and $t \ge 0$, when a question is solved within the time $t$
with probability $1 - e^{-at}$, a right answer is worth $w$, a wrong or missing answer $0$, and a
unit of time costs $c$, the number $V(t)$ is the mean value of working for the time $t$ and then
answering.

Source: introduced here. -/
noncomputable def fixedValue (w a c t : ℝ) : ℝ := w * (1 - Real.exp (-(a * t))) - c * t

/-- **The best fixed time.** For real numbers $w$, $a$ and $c$, $$t^* = \max\bigl(0,
\log(wa/c)/a\bigr).$$ It is used for $w, a, c > 0$, where $wa/c > 0$.

Source: introduced here. -/
noncomputable def bestTime (w a c : ℝ) : ℝ := max 0 (Real.log (w * a / c) / a)

/-- **The value of stopping at the solution or at a fixed time.** For real numbers $w$, $a$, $c$ and
$t$, $$C(t) = (w - c/a)\,(1 - e^{-at}).$$ For $a > 0$ and $t \ge 0$, a solution time with the
exponential law of rate $a$, a value $w$ of a right answer and a cost $c$ of a unit of time, it is
the mean value of the rule that works until the question is solved or the time $t$ has passed,
whichever comes first, when a check tells at once that the answer is right.

Source: introduced here. -/
noncomputable def checkedValue (w a c t : ℝ) : ℝ := (w - c / a) * (1 - Real.exp (-(a * t)))

/-- **The total value of times spent on several questions.** For a finite set of questions with real
values $w_j$, rates $a_j$ and times $t_j$, $$U(t) = \sum_j w_j\,(1 - e^{-a_j t_j}).$$ For $a_j > 0$
and $t_j \ge 0$, when question $j$ is solved within the time $t_j$ with probability
$1 - e^{-a_j t_j}$, it is the mean total value of the right answers.

Source: introduced here. -/
noncomputable def totalValue {ι : Type*} [Fintype ι] (w a t : ι → ℝ) : ℝ :=
  ∑ i, w i * (1 - Real.exp (-(a i * t i)))

-- The tangent line of `t ↦ e^{-a t}` at `s` lies below the curve.
private lemma exp_tangent_le (a s t : ℝ) :
    Real.exp (-(a * s)) * (1 - a * (t - s)) ≤ Real.exp (-(a * t)) := by
  have h1 := Real.add_one_le_exp (-(a * (t - s)))
  have h2 : Real.exp (-(a * t)) = Real.exp (-(a * s)) * Real.exp (-(a * (t - s))) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

-- The same, strictly away from the point of contact.
private lemma exp_tangent_lt {a s t : ℝ} (ha : a ≠ 0) (hst : t ≠ s) :
    Real.exp (-(a * s)) * (1 - a * (t - s)) < Real.exp (-(a * t)) := by
  have hx : -(a * (t - s)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero ha fun h => hst (by linarith))
  have h1 := Real.add_one_lt_exp hx
  have h2 : Real.exp (-(a * t)) = Real.exp (-(a * s)) * Real.exp (-(a * (t - s))) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

-- At the interior best time, the marginal value `w a e^{-a t}` equals the cost `c`.
private lemma exp_log_time {w a c : ℝ} (hw : 0 < w) (ha : 0 < a) (hc : 0 < c) :
    w * a * Real.exp (-(a * (Real.log (w * a / c) / a))) = c := by
  have hpos : 0 < w * a / c := by positivity
  rw [show a * (Real.log (w * a / c) / a) = Real.log (w * a / c) by field_simp,
    Real.exp_neg, Real.exp_log hpos]
  field_simp

-- For `c ≤ w a` the best time is `log (w a / c) / a`.
private lemma bestTime_of_le {w a c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : c ≤ w * a) :
    bestTime w a c = Real.log (w * a / c) / a :=
  max_eq_right (div_nonneg (Real.log_nonneg ((one_le_div hc).2 h)) ha.le)

-- For `w a ≤ c` the best time is `0`.
private lemma bestTime_of_ge {w a c : ℝ} (hw : 0 < w) (ha : 0 < a) (hc : 0 < c)
    (h : w * a ≤ c) : bestTime w a c = 0 := by
  refine max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ ha.le)
  exact Real.log_nonpos (by positivity) ((div_le_one hc).2 h)

/-- **For $w, a, c > 0$, the value $w(1 - e^{-at}) - ct$ over $t \ge 0$ is largest exactly at
$t^* = \max(0, \log(wa/c)/a)$; the largest value is $w - c/a - (c/a)\log(wa/c)$ if $wa \ge c$
and $0$ if $wa \le c$.** Let $w, a, c > 0$, let $V(t) = w(1 - e^{-at}) - ct$ and
$t^* = \max(0, \log(wa/c)/a)$. Then:

1. $t^* \ge 0$;
2. $V(t) < V(t^*)$ for every $t \ge 0$ with $t \ne t^*$;
3. if $c \le wa$, then $t^* = \log(wa/c)/a$ and $V(t^*) = w - c/a - (c/a)\log(wa/c)$;
4. if $wa \le c$, then $t^* = 0$ and $V(t^*) = 0$.

Source: derived here, except that the fact that $t^*$ is a maximizer follows from the sufficiency
of the Karush–Kuhn–Tucker conditions for convex problems, once they are verified here:
S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §5.5.3 (not read; unverified); that it
is the only one is derived here. -/
theorem best_fixed_time {w a c : ℝ} (hw : 0 < w) (ha : 0 < a) (hc : 0 < c) :
    0 ≤ bestTime w a c ∧
    (∀ t, 0 ≤ t → t ≠ bestTime w a c →
      fixedValue w a c t < fixedValue w a c (bestTime w a c)) ∧
    (c ≤ w * a → bestTime w a c = Real.log (w * a / c) / a ∧
      fixedValue w a c (bestTime w a c) = w - c / a - c / a * Real.log (w * a / c)) ∧
    (w * a ≤ c → bestTime w a c = 0 ∧ fixedValue w a c (bestTime w a c) = 0) := by
  refine ⟨le_max_left _ _, fun t ht hne => ?_, fun h => ⟨bestTime_of_le ha hc h, ?_⟩,
    fun h => ⟨bestTime_of_ge hw ha hc h, ?_⟩⟩
  · rcases le_or_gt c (w * a) with h | h
    · have he : w * a * Real.exp (-(a * bestTime w a c)) = c := by
        rw [bestTime_of_le ha hc h]; exact exp_log_time hw ha hc
      have hlt := mul_lt_mul_of_pos_left (exp_tangent_lt ha.ne' hne) hw
      have key : w * (Real.exp (-(a * bestTime w a c)) * (1 - a * (t - bestTime w a c))) =
          w * Real.exp (-(a * bestTime w a c)) - c * (t - bestTime w a c) := by
        linear_combination (bestTime w a c - t) * he
      simp only [fixedValue]
      linarith
    · rw [bestTime_of_ge hw ha hc h.le] at hne ⊢
      have hlt := exp_tangent_lt (s := 0) ha.ne' hne
      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
      norm_num at hlt
      have h1 := mul_lt_mul_of_pos_left (show 1 - Real.exp (-(a * t)) < a * t by linarith) hw
      have h2 := mul_lt_mul_of_pos_right h htp
      simp only [fixedValue]
      norm_num
      nlinarith
  · rw [bestTime_of_le ha hc h]
    have hE : Real.exp (-(a * (Real.log (w * a / c) / a))) = c / (w * a) := by
      rw [eq_div_iff (by positivity)]; linarith [exp_log_time hw ha hc]
    simp only [fixedValue]
    rw [hE]
    field_simp
  · rw [bestTime_of_ge hw ha hc h]
    simp [fixedValue]

/-- **For a solution time $\tau$ with the exponential law of rate $a > 0$ and real numbers $w$
and $c$: for every $t \ge 0$, $E\min(\tau, t) = (1 - e^{-at})/a$ and
$E[w\,\mathbf{1}\{\tau \le t\} - c\min(\tau, t)] = (w - c/a)(1 - e^{-at})$; and
$E[w - c\tau] = w - c/a$.** Let $\tau$ be a real random variable with the exponential law of rate
$a > 0$, of density $a e^{-ax}$ on $x \ge 0$, and let $w$ and $c$ be real numbers. Then:

1. $E\min(\tau, t) = (1 - e^{-at})/a$ for every $t \ge 0$;
2. $E[w\,\mathbf{1}\{\tau \le t\} - c\min(\tau, t)] = (w - c/a)(1 - e^{-at})$ for every
   $t \ge 0$;
3. $E[w - c\tau] = w - c/a$.

When $\tau$ is the time needed to solve a question, a right answer is worth $w$, a unit of time
costs $c$ and a check tells at once that the answer is right, item 1 is the mean time spent and item
2 the mean value of the rule that stops at the solution or at the time $t$; item 3 is the mean value
of never stopping before the solution.

Source: derived here, except that item 2 with $w = 1$ and $c = 0$ is the distribution function
$1 - e^{-at}$ of the exponential law of rate $a$ at $t \ge 0$, and item 3 is a linear function of
its mean $1/a$: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II,
2nd ed. (1971), §I.3 (not read; unverified). -/
theorem until_solved {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : Ω → ℝ} {a : ℝ}
    (ha : 0 < a) (hτ : HasLaw τ (expMeasure a) P) (w c : ℝ) :
    (∀ t, 0 ≤ t → ∫ ω, min (τ ω) t ∂P = (1 - Real.exp (-(a * t))) / a) ∧
    (∀ t, 0 ≤ t → ∫ ω, ((Set.Iic t).indicator (fun _ => w) (τ ω) - c * min (τ ω) t) ∂P =
      checkedValue w a c t) ∧
    ∫ ω, (w - c * τ ω) ∂P = w - c / a := by
  have hμ := isProbabilityMeasure_expMeasure ha
  have hP : IsProbabilityMeasure P := hτ.isProbabilityMeasure_iff.2 hμ
  have hcdf : ∀ x, 0 ≤ x → (expMeasure a).real (Iic x) = 1 - Real.exp (-(a * x)) := fun x hx =>
    measureReal_le_of_hasLaw_expMeasure ha (HasLaw.id (μ := expMeasure a)) hx
  have hsurv : ∀ x, 0 ≤ x → (expMeasure a).real (Ioi x) = Real.exp (-(a * x)) := by
    intro x hx
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hcdf x hx]
    ring
  have hpos : ∀ᵐ x ∂(expMeasure a), 0 < x := by
    have h0 := hcdf 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero] at h0
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext; simp]
    exact (measureReal_eq_zero_iff).1 (by linarith)
  have hint : ∀ t, 0 ≤ t → Integrable (fun x : ℝ => min x t) (expMeasure a) := by
    intro t ht
    refine Integrable.of_bound (by fun_prop) t ?_
    filter_upwards [hpos] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx.le ht)]
    exact min_le_right _ _
  have hmin : ∀ t, 0 ≤ t → ∫ x, min x t ∂(expMeasure a) = (1 - Real.exp (-(a * t))) / a := by
    intro t ht
    rw [(hint t ht).integral_eq_integral_meas_lt
      (by filter_upwards [hpos] with x hx; exact le_min hx.le ht)]
    have hcongr : EqOn (fun s => (expMeasure a).real {x | s < min x t})
        ((Iio t).indicator (fun s => Real.exp (-a * s))) (Ioi 0) := by
      intro s hs
      by_cases hst : s < t
      · have : {x : ℝ | s < min x t} = Ioi s := by ext x; simp [lt_min_iff, hst]
        simp only
        rw [this, hsurv s (le_of_lt hs), indicator_of_mem hst, neg_mul]
      · have : {x : ℝ | s < min x t} = ∅ := by
          ext x; simp only [lt_min_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _; exact hst
        simp only
        rw [this, indicator_of_notMem hst]
        simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      ScalarCalculus.integral_expDecay ha, neg_mul]
  have htr : ∀ t, 0 ≤ t → ∫ ω, min (τ ω) t ∂P = ∫ x, min x t ∂(expMeasure a) := by
    intro t _
    exact hτ.integral_comp (f := fun x => min x t) (by fun_prop)
  refine ⟨fun t ht => (htr t ht).trans (hmin t ht), fun t ht => ?_, ?_⟩
  · have hf : AEStronglyMeasurable
        (fun x : ℝ => (Iic t).indicator (fun _ => w) x - c * min x t) (expMeasure a) :=
      ((measurable_const.indicator measurableSet_Iic).sub
        (measurable_const.mul (measurable_id.min measurable_const))).aestronglyMeasurable
    rw [show (∫ ω, ((Iic t).indicator (fun _ => w) (τ ω) - c * min (τ ω) t) ∂P) =
        ∫ x, ((Iic t).indicator (fun _ => w) x - c * min x t) ∂(expMeasure a) from
        hτ.integral_comp hf,
      integral_sub ((integrable_const w).indicator measurableSet_Iic)
        ((hint t ht).const_mul c),
      integral_indicator_const w measurableSet_Iic, integral_const_mul, hmin t ht, hcdf t ht,
      checkedValue, smul_eq_mul]
    field_simp
  · rw [integral_sub (integrable_const w) ((hτ.integrable_of_expMeasure ha).const_mul c),
      integral_const, integral_const_mul, hτ.integral_eq_inv_of_expMeasure ha]
    simp [div_eq_mul_inv]

/-- **For $a > 0$ and real numbers $w$, $c$, let $C(t) = (w - c/a)(1 - e^{-at})$: if $c < wa$,
then $C(t) < w - c/a$ for every $t$ and $C(t) \to w - c/a$ as $t \to \infty$; if $wa \le c$, then
$C(t) \le 0$ for every $t \ge 0$ and $w - c/a \le 0$; and if $w, c > 0$, then
$\max(0, w - c/a) - V(t^*) = c\,t^*$, where $V(t) = w(1 - e^{-at}) - ct$ and
$t^* = \max(0, \log(wa/c)/a)$.** Let $a > 0$, let $w$ and $c$ be real numbers, and let $C$, $V$
and $t^*$ be as above. Then:

1. if $c < wa$, then $C(t) < w - c/a$ for every real $t$, and $C(t) \to w - c/a$ as
   $t \to \infty$;
2. if $wa \le c$, then $C(t) \le 0$ for every $t \ge 0$, and $w - c/a \le 0$;
3. if $w > 0$ and $c > 0$, then $\max(0, w - c/a) - V(t^*) = c\,t^*$.

For $w, c > 0$, the number $\max(0, w - c/a)$ is the largest of $w - c/a$ and of the values $C(t)$,
$t \ge 0$, and $V(t^*)$ is the largest value $V(t)$, $t \ge 0$; item 3 says that their difference is
$c\,t^* = (c/a)\log(wa/c)$ when $wa \ge c$, and that both sides are $0$ when $wa \le c$.

Source: derived here. -/
theorem check_worth {w a c : ℝ} (ha : 0 < a) :
    (c < w * a → (∀ t, checkedValue w a c t < w - c / a) ∧
      Tendsto (checkedValue w a c) atTop (𝓝 (w - c / a))) ∧
    (w * a ≤ c → (∀ t, 0 ≤ t → checkedValue w a c t ≤ 0) ∧ w - c / a ≤ 0) ∧
    (0 < w → 0 < c →
      max 0 (w - c / a) - fixedValue w a c (bestTime w a c) = c * bestTime w a c) := by
  refine ⟨fun h => ⟨fun t => ?_, ?_⟩, fun h => ⟨fun t ht => ?_, ?_⟩, fun hw hc => ?_⟩
  · have hpos : 0 < w - c / a := by linarith [(div_lt_iff₀ ha).2 h]
    have := mul_pos hpos (Real.exp_pos (-(a * t)))
    simp only [checkedValue]
    nlinarith
  · have hE : Tendsto (fun t => Real.exp (-(a * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
    have := (hE.const_sub 1).const_mul (w - c / a)
    change Tendsto (fun t => (w - c / a) * (1 - Real.exp (-(a * t)))) atTop _
    simpa using this
  · have hle : w - c / a ≤ 0 := by linarith [(le_div_iff₀ ha).2 h]
    have hE : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    simp only [checkedValue]
    nlinarith
  · linarith [(le_div_iff₀ ha).2 h]
  · obtain ⟨-, -, h3, h4⟩ := best_fixed_time hw ha hc
    rcases le_or_gt c (w * a) with h | h
    · obtain ⟨hb, hv⟩ := h3 h
      have : 0 ≤ w - c / a := by linarith [(div_le_iff₀ ha).2 h]
      rw [hv, hb, max_eq_right this]
      ring
    · obtain ⟨hb, hv⟩ := h4 h.le
      have : w - c / a ≤ 0 := by linarith [(le_div_iff₀ ha).2 h.le]
      rw [hv, hb, max_eq_left this]
      ring


-- The derivative of `a ↦ log (w a / c) / a` for `a > 0`.
private lemma hasDerivAt_logTime {w c x : ℝ} (hw : 0 < w) (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun a => Real.log (w * a / c) / a)
      ((1 - Real.log (w * x / c)) / x ^ 2) x := by
  have h1 : HasDerivAt (fun a => w * a / c) (w / c) x := by
    simpa using ((hasDerivAt_id x).const_mul w).div_const c
  have h2 := (h1.log (by positivity)).div (hasDerivAt_id x) hx.ne'
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp

/-- **For $w, c > 0$, the time $t^*(a) = \max(0, \log(wa/c)/a)$ is $0$ for $0 < a \le c/w$,
strictly increasing on $[c/w, ec/w]$ and strictly decreasing on $[ec/w, \infty)$; among $a > 0$
it is largest only at $a = ec/w$, with the value $w/(ec)$, and it tends to $0$ as
$a \to \infty$.** Let $w, c > 0$ and $t^*(a) = \max(0, \log(wa/c)/a)$. Then:

1. $t^*(a) = 0$ for every $a$ with $0 < a \le c/w$;
2. $t^*$ is strictly increasing on $[c/w, ec/w]$;
3. $t^*$ is strictly decreasing on $[ec/w, \infty)$;
4. $t^*(ec/w) = w/(ec)$;
5. $t^*(a) < w/(ec)$ for every $a > 0$ with $a \ne ec/w$;
6. $t^*(a) \to 0$ as $a \to \infty$.

Source: derived here. -/
theorem time_and_difficulty {w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    (∀ a, 0 < a → a ≤ c / w → bestTime w a c = 0) ∧
    StrictMonoOn (fun a => bestTime w a c) (Set.Icc (c / w) (Real.exp 1 * c / w)) ∧
    StrictAntiOn (fun a => bestTime w a c) (Set.Ici (Real.exp 1 * c / w)) ∧
    bestTime w (Real.exp 1 * c / w) c = w / (Real.exp 1 * c) ∧
    (∀ a, 0 < a → a ≠ Real.exp 1 * c / w → bestTime w a c < w / (Real.exp 1 * c)) ∧
    Tendsto (fun a => bestTime w a c) atTop (𝓝 0) := by
  set F : ℝ → ℝ := fun a => Real.log (w * a / c) / a with hF
  have hcw : 0 < c / w := div_pos hc hw
  have he1 : 1 < Real.exp 1 := by simp
  have hlow : c / w < Real.exp 1 * c / w := by
    rw [mul_div_assoc]; exact lt_mul_of_one_lt_left hcw he1
  -- `w a / c ≥ 1` for `a ≥ c / w`, so that the best time is `F a` there.
  have hge : ∀ a, c / w ≤ a → bestTime w a c = F a := by
    intro a ha
    exact bestTime_of_le (hcw.trans_le ha) hc (by rw [div_le_iff₀ hw] at ha; linarith)
  have hcont : ContinuousOn F (Ioi 0) := fun x hx =>
    (hasDerivAt_logTime hw hc hx).continuousAt.continuousWithinAt
  -- `log (w a / c) < 1` exactly when `a < e c / w`.
  have hlog : ∀ a, 0 < a → (Real.log (w * a / c) < 1 ↔ a < Real.exp 1 * c / w) := by
    intro a ha
    rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hc, lt_div_iff₀ hw]
    constructor <;> intro h <;> linarith
  have hlog' : ∀ a, 0 < a → (1 < Real.log (w * a / c) ↔ Real.exp 1 * c / w < a) := by
    intro a ha
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hc, div_lt_iff₀ hw]
    constructor <;> intro h <;> linarith
  have hmono : StrictMonoOn F (Icc (c / w) (Real.exp 1 * c / w)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcont.mono fun x hx => hcw.trans_le hx.1) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hcw.trans hx.1
    rw [(hasDerivAt_logTime hw hc hx0).deriv]
    have := (hlog x hx0).2 hx.2
    exact div_pos (by linarith) (by positivity)
  have hanti : StrictAntiOn F (Ici (Real.exp 1 * c / w)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (hcont.mono fun x hx => (hcw.trans hlow).trans_le hx) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := (hcw.trans hlow).trans hx
    rw [(hasDerivAt_logTime hw hc hx0).deriv]
    have := (hlog' x hx0).2 hx
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  refine ⟨fun a ha hac => bestTime_of_ge hw ha hc (by rw [le_div_iff₀ hw] at hac; linarith),
    fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, ?_, fun a ha hne => ?_, ?_⟩
  · change bestTime w x c < bestTime w y c
    rw [hge x hx.1, hge y hy.1]; exact hmono hx hy hxy
  · change bestTime w y c < bestTime w x c
    rw [hge x (hlow.le.trans hx), hge y (hlow.le.trans hy)]; exact hanti hx hy hxy
  · rw [hge _ hlow.le]
    simp only [hF]
    rw [show w * (Real.exp 1 * c / w) / c = Real.exp 1 by field_simp, Real.log_exp]
    field_simp
  · refine max_lt (by positivity) ?_
    have hu : 0 < w * a / c := by positivity
    have hne1 : Real.log (w * a / c) ≠ 1 := by
      intro h
      have hu1 : w * a / c = Real.exp 1 := by rw [← h, Real.exp_log hu]
      apply hne
      rw [eq_div_iff hw.ne']
      rw [div_eq_iff hc.ne'] at hu1
      linarith
    have key := Real.mul_exp_neg_lt_exp_neg_one hne1
    rw [Real.exp_neg, Real.exp_log hu, Real.exp_neg] at key
    have : Real.log (w * a / c) / a = w / c * (Real.log (w * a / c) * (w * a / c)⁻¹) := by
      field_simp
    rw [this]
    calc w / c * (Real.log (w * a / c) * (w * a / c)⁻¹) < w / c * (Real.exp 1)⁻¹ :=
          mul_lt_mul_of_pos_left key (div_pos hw hc)
      _ = w / (Real.exp 1 * c) := by field_simp
  · have h1 : Tendsto (fun a => Real.log a ^ 1 / (1 * a + 0)) atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun a : ℝ => Real.log (w / c) / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto F atTop (𝓝 0) := by
      have := h1.add h2
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with a ha
      simp only [hF, pow_one, one_mul, add_zero]
      rw [show w * a / c = a * (w / c) by ring, Real.log_mul ha.ne' (by positivity)]
      ring
    have := (tendsto_const_nhds (x := (0 : ℝ))).max h3
    rw [max_self] at this
    exact this


-- With `λ` in place of `c`, a positive best time has marginal value `λ`.
private lemma marginal_of_pos {w a l : ℝ} (hw : 0 < w) (ha : 0 < a) (hl : 0 < l)
    (h : 0 < bestTime w a l) : w * a * Real.exp (-(a * bestTime w a l)) = l := by
  have hle : l ≤ w * a := by
    by_contra hlt
    rw [bestTime_of_ge hw ha hl (le_of_not_ge hlt)] at h
    exact lt_irrefl 0 h
  rw [bestTime_of_le ha hl hle]
  exact exp_log_time hw ha hl

-- A zero best time means that the marginal value at `0` is at most `λ`.
private lemma le_of_zero {w a l : ℝ} (ha : 0 < a) (hl : 0 < l) (h : bestTime w a l = 0) :
    w * a ≤ l := by
  by_contra hlt
  have hlt : l < w * a := lt_of_not_ge hlt
  have : 0 < Real.log (w * a / l) / a :=
    div_pos (Real.log_pos ((one_lt_div hl).2 hlt)) ha
  rw [bestTime_of_le ha hl hlt.le] at h
  linarith

-- The best time at the price `λ` does not increase with `λ`.
private lemma bestTime_anti {w a l l' : ℝ} (hw : 0 < w) (ha : 0 < a) (hl : 0 < l)
    (hll : l ≤ l') : bestTime w a l' ≤ bestTime w a l := by
  have hl' : 0 < l' := hl.trans_le hll
  unfold bestTime
  refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ ha.le)
  exact Real.log_le_log (div_pos (mul_pos hw ha) hl')
    (div_le_div_of_nonneg_left (mul_pos hw ha).le hl hll)

-- It decreases strictly where it is positive.
private lemma bestTime_lt {w a l l' : ℝ} (hw : 0 < w) (ha : 0 < a) (hl : 0 < l)
    (hll : l < l') (h : 0 < bestTime w a l') : bestTime w a l' < bestTime w a l := by
  have hl' : 0 < l' := hl.trans hll
  have hpos : 0 < Real.log (w * a / l') / a := by
    unfold bestTime at h
    rcases max_cases 0 (Real.log (w * a / l') / a) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at h
    · exact absurd h (lt_irrefl 0)
    · exact h
  have : Real.log (w * a / l') / a < Real.log (w * a / l) / a := by
    refine div_lt_div_of_pos_right ?_ ha
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_left (by positivity) hl hll)
  unfold bestTime
  rw [max_eq_right hpos.le]
  exact this.trans_le (le_max_right _ _)

-- The best time at the price `w a e^{-a B}` is `B`, for `B ≥ 0`.
private lemma bestTime_at {w a B : ℝ} (hw : 0 < w) (ha : 0 < a) (hB : 0 ≤ B) :
    bestTime w a (w * a * Real.exp (-(a * B))) = B := by
  unfold bestTime
  rw [show w * a / (w * a * Real.exp (-(a * B))) = Real.exp (a * B) by
      rw [Real.exp_neg]; field_simp, Real.log_exp]
  rw [show a * B / a = B by field_simp]
  exact max_eq_right hB

-- The best time is continuous in the price `λ > 0`.
private lemma continuousOn_bestTime {w a : ℝ} (hw : 0 < w) (ha : 0 < a) :
    ContinuousOn (fun l => bestTime w a l) (Ioi 0) := by
  unfold bestTime
  refine ContinuousOn.sup continuousOn_const (ContinuousOn.div_const ?_ a)
  refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun x hx => ?_) fun x hx => ?_
  · exact ne_of_gt hx
  · exact (div_pos (mul_pos hw ha) hx).ne'

-- Per question, the gain of the best time over another nonnegative time, with the price `λ`
-- of the time it uses.
private lemma gain_nonneg {w a l t : ℝ} (hw : 0 < w) (ha : 0 < a) (hl : 0 < l) (ht : 0 ≤ t) :
    0 ≤ w * (Real.exp (-(a * t)) - Real.exp (-(a * bestTime w a l))) +
      l * (t - bestTime w a l) ∧
    (t ≠ bestTime w a l → 0 < w * (Real.exp (-(a * t)) - Real.exp (-(a * bestTime w a l))) +
      l * (t - bestTime w a l)) := by
  set s := bestTime w a l with hs
  -- the price term: `(λ - w a e^{-a s}) (t - s) ≥ 0`
  have hm : 0 ≤ (l - w * a * Real.exp (-(a * s))) * (t - s) := by
    have hs0 : 0 ≤ s := le_max_left _ _
    rcases hs0.lt_or_eq with h | h
    · rw [show w * a * Real.exp (-(a * s)) = l from marginal_of_pos hw ha hl h]
      simp
    · have := le_of_zero ha hl h.symm
      rw [← h]
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact mul_nonneg (by linarith) (by linarith)
  have key : w * (Real.exp (-(a * t)) - Real.exp (-(a * s))) + l * (t - s) -
      ((l - w * a * Real.exp (-(a * s))) * (t - s)) =
      w * (Real.exp (-(a * t)) - Real.exp (-(a * s)) * (1 - a * (t - s))) := by ring
  refine ⟨?_, fun hne => ?_⟩
  · have := mul_le_mul_of_nonneg_left (exp_tangent_le a s t) hw.le
    nlinarith
  · have := mul_lt_mul_of_pos_left (exp_tangent_lt ha.ne' hne) hw
    nlinarith

/-- **For a nonempty finite set of questions with values $w_j > 0$ and rates $a_j > 0$, and
$t_j(\lambda) = \max(0, \log(w_j a_j/\lambda)/a_j)$ for $\lambda > 0$: every question with
$t_j(\lambda) > 0$ has the marginal value $w_j a_j e^{-a_j t_j(\lambda)} = \lambda$; for every
$B > 0$ exactly one $\lambda > 0$ has $\sum_j t_j(\lambda) = B$; $t(\lambda)$ is the only maximizer
of $\sum_j w_j(1 - e^{-a_j t_j})$ over $t \ge 0$ with $\sum_j t_j \le \sum_j t_j(\lambda)$;
$\lambda$ decreases as $\sum_j t_j(\lambda)$ grows; and if one question $k$ has the largest
$w_j a_j$ and no other has it, every small enough total goes to $k$ alone.** Let the set of
questions be finite and nonempty, let $w_j > 0$ and $a_j > 0$, let
$t_j(\lambda) = \max(0, \log(w_j a_j/\lambda)/a_j)$ for $\lambda > 0$ and
$U(t) = \sum_j w_j (1 - e^{-a_j t_j})$. Then:

1. for every $\lambda > 0$ and every $j$: if $t_j(\lambda) > 0$, then
   $w_j a_j e^{-a_j t_j(\lambda)} = \lambda$, and if $t_j(\lambda) = 0$, then $w_j a_j \le \lambda$;
2. for every $B > 0$ there is exactly one $\lambda > 0$ with $\sum_j t_j(\lambda) = B$;
3. for every $\lambda > 0$ and every family $t$ with $t_j \ge 0$ for every $j$,
   $\sum_j t_j \le \sum_j t_j(\lambda)$ and $t \ne t(\lambda)$, $U(t) < U(t(\lambda))$;
4. for $\lambda, \lambda' > 0$, if $\sum_j t_j(\lambda) < \sum_j t_j(\lambda')$, then
   $\lambda' < \lambda$;
5. if a question $k$ has $w_j a_j < w_k a_k$ for every $j \ne k$, there is $B_0 > 0$ such that
   $t_j(\lambda) = 0$ for every $j \ne k$ and every $\lambda > 0$ with
   $\sum_j t_j(\lambda) \le B_0$.

The number $\lambda$ is the common marginal value of time: $t_j(\lambda)$ is the best fixed time of
question $j$ when a unit of time costs $\lambda$.

Source: derived here, except that the fact that $t(\lambda)$ is a maximizer in item 3 follows from
the sufficiency of the Karush–Kuhn–Tucker conditions for convex problems, once they are verified
here: S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §5.5.3 (not read; unverified); that
it is the only one is derived here. Background: B. O. Koopman, *The theory of search. III. The
optimum distribution of searching effort*, Operations Research 5 (1957), 613–626 (not read;
unverified). -/
theorem time_budget {ι : Type*} [Fintype ι] [Nonempty ι] {w a : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) :
    (∀ lam, 0 < lam → ∀ i, (0 < bestTime (w i) (a i) lam →
      w i * a i * Real.exp (-(a i * bestTime (w i) (a i) lam)) = lam) ∧
      (bestTime (w i) (a i) lam = 0 → w i * a i ≤ lam)) ∧
    (∀ B, 0 < B → ∃! lam, 0 < lam ∧ ∑ i, bestTime (w i) (a i) lam = B) ∧
    (∀ lam, 0 < lam → ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i ≤ ∑ i, bestTime (w i) (a i) lam →
      t ≠ (fun i => bestTime (w i) (a i) lam) →
      totalValue w a t < totalValue w a (fun i => bestTime (w i) (a i) lam)) ∧
    (∀ lam lam', 0 < lam → 0 < lam' →
      ∑ i, bestTime (w i) (a i) lam < ∑ i, bestTime (w i) (a i) lam' → lam' < lam) ∧
    (∀ k, (∀ j, j ≠ k → w j * a j < w k * a k) → ∃ B₀, 0 < B₀ ∧ ∀ lam, 0 < lam →
      ∑ i, bestTime (w i) (a i) lam ≤ B₀ → ∀ j, j ≠ k → bestTime (w j) (a j) lam = 0) := by
  set S : ℝ → ℝ := fun l => ∑ i, bestTime (w i) (a i) l with hS
  have hnn : ∀ i l, 0 ≤ bestTime (w i) (a i) l := fun i l => le_max_left _ _
  have hanti : ∀ l l', 0 < l → l ≤ l' → S l' ≤ S l := fun l l' hl hll =>
    Finset.sum_le_sum fun i _ => bestTime_anti (hw i) (ha i) hl hll
  have hstrict : ∀ l l', 0 < l → l < l' → 0 < S l' → S l' < S l := by
    intro l l' hl hll hpos
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < bestTime (w j) (a j) l' := by
      by_contra hno
      push Not at hno
      have : S l' ≤ 0 := Finset.sum_nonpos fun i hi => hno i hi
      linarith
    exact Finset.sum_lt_sum (fun i _ => bestTime_anti (hw i) (ha i) hl hll.le)
      ⟨j, Finset.mem_univ _, bestTime_lt (hw j) (ha j) hl hll hj⟩
  refine ⟨fun l hl i => ⟨marginal_of_pos (hw i) (ha i) hl, le_of_zero (ha i) hl⟩,
    fun B hB => ?_, fun l hl t ht hsum hne => ?_, fun l l' hl hl' hlt => ?_, fun k hk => ?_⟩
  · -- existence by the intermediate value theorem, uniqueness by strict decrease
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    set l0 := w i₀ * a i₀ * Real.exp (-(a i₀ * B)) with hl0
    have hl0pos : 0 < l0 := by have := hw i₀; have := ha i₀; positivity
    set L1 := ∑ i, w i * a i with hL1
    have hle1 : ∀ i, w i * a i ≤ L1 := fun i =>
      Finset.single_le_sum (f := fun i => w i * a i)
        (fun j _ => (mul_pos (hw j) (ha j)).le) (Finset.mem_univ i)
    have h01 : l0 ≤ L1 := by
      refine le_trans ?_ (hle1 i₀)
      have : Real.exp (-(a i₀ * B)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := ha i₀; nlinarith)
      have := mul_pos (hw i₀) (ha i₀)
      nlinarith
    have hSL1 : S L1 = 0 := Finset.sum_eq_zero fun i _ =>
      bestTime_of_ge (hw i) (ha i) (hl0pos.trans_le h01) (hle1 i)
    have hSl0 : B ≤ S l0 := by
      have := Finset.single_le_sum (f := fun i => bestTime (w i) (a i) l0)
        (fun j _ => hnn j l0) (Finset.mem_univ i₀)
      rw [bestTime_at (hw i₀) (ha i₀) hB.le] at this
      exact this
    have hcont : ContinuousOn S (Icc l0 L1) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_bestTime (hw i) (ha i)).mono fun x hx => hl0pos.trans_le hx.1
    obtain ⟨l, hlI, hlS⟩ := intermediate_value_Icc' h01 hcont ⟨hSL1 ▸ hB.le, hSl0⟩
    have hlpos : 0 < l := hl0pos.trans_le hlI.1
    refine ⟨l, ⟨hlpos, hlS⟩, fun y ⟨hy, hyS⟩ => ?_⟩
    rcases lt_trichotomy y l with h | h | h
    · have := hstrict y l hy h (by rw [hlS]; exact hB)
      simp only [hS] at this hyS hlS
      linarith
    · exact h
    · have := hstrict l y hlpos h (by simp only [hS]; rw [hyS]; exact hB)
      simp only [hS] at this hyS hlS
      linarith
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    set s : ι → ℝ := fun i => bestTime (w i) (a i) l with hs
    have hpos : 0 < ∑ i, (w i * (Real.exp (-(a i * t i)) - Real.exp (-(a i * s i))) +
        l * (t i - s i)) :=
      Finset.sum_pos' (fun i _ => (gain_nonneg (hw i) (ha i) hl (ht i)).1)
        ⟨j, Finset.mem_univ _, (gain_nonneg (hw j) (ha j) hl (ht j)).2 hj⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hpos
    have hdiff : totalValue w a s - totalValue w a t =
        ∑ i, w i * (Real.exp (-(a i * t i)) - Real.exp (-(a i * s i))) := by
      simp only [totalValue]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hlam : l * (∑ i, t i - ∑ i, s i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hl.le (by simp only [hs]; linarith)
    linarith
  · by_contra hge
    have := hanti l l' hl (le_of_not_gt hge)
    simp only [hS] at this
    linarith
  · -- a level `μ` below `w_k a_k` and above every other `w_j a_j`
    classical
    let g : ι → ℝ := fun j => if j = k then w k * a k / 2 else w j * a j
    set μ := Finset.univ.sup' Finset.univ_nonempty g with hμ
    have hwk : 0 < w k * a k := mul_pos (hw k) (ha k)
    have hμpos : 0 < μ := by
      have := Finset.le_sup' g (Finset.mem_univ k)
      simp only [g, ↓reduceIte] at this
      linarith
    have hμlt : μ < w k * a k := by
      refine (Finset.sup'_lt_iff _).2 fun j _ => ?_
      by_cases hj : j = k
      · simp only [g, hj, ↓reduceIte]; linarith
      · simp only [g, hj, ↓reduceIte]; exact hk j hj
    have hμge : ∀ j, j ≠ k → w j * a j ≤ μ := fun j hj => by
      have := Finset.le_sup' g (Finset.mem_univ j)
      simpa [g, hj] using this
    refine ⟨Real.log (w k * a k / μ) / a k,
      div_pos (Real.log_pos ((one_lt_div hμpos).2 hμlt)) (ha k), fun l hl hSl j hj => ?_⟩
    by_contra hne
    have hpos : 0 < bestTime (w j) (a j) l := lt_of_le_of_ne (hnn j l) (Ne.symm hne)
    have hlj : l < w j * a j := by
      by_contra hc
      exact hne (bestTime_of_ge (hw j) (ha j) hl (le_of_not_gt hc))
    have hlμ : l < μ := hlj.trans_le (hμge j hj)
    have hk1 : Real.log (w k * a k / μ) / a k < bestTime (w k) (a k) l := by
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      refine div_lt_div_of_pos_right ?_ (ha k)
      exact Real.log_lt_log (div_pos hwk hμpos) (div_lt_div_of_pos_left hwk hl hlμ)
    have hk2 := Finset.single_le_sum (f := fun i => bestTime (w i) (a i) l)
      (fun i _ => hnn i l) (Finset.mem_univ k)
    linarith

end MathlibExt.Probability.Decision.ThinkingTime
