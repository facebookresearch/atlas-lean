/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import CSLibExt.Algorithms.Lean.MDP.MonotonePolicyImprovement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A very high score need not be a good answer

A judge gives an answer its true value plus a random error. One keeps only the answers with a
score above a threshold $t$. Are answers with higher scores better? What happens when the threshold
is very high?

The answers $y$ form a finite set, with probabilities $q(y)$ and true values $v(y)$. The score is
$v(y) + e$, with an error $e$ independent of the answer whose tail $G(s) = P(e \ge s)$ is positive
for every $s$. The law studied is $q_t(y) \propto q(y)\, G(t - v(y))$, which stands for the law of
the answer given that the score is at least $t$.

* `selected`: the law $q_t$.
* `selected_mean`: for a nonincreasing tail, the mean value of the selected answers is at least the
  mean value without selection; if the ratios $G(s + d)/G(s)$, $d \ge 0$, do not increase with $s$,
  it does not decrease with the threshold.
* `selected_tail_limits`: for positive probabilities $q$, as the threshold grows, $q_t$ tends to $q$
  restricted to the answers of largest value and normalized when $G(s + h)/G(s) \to 0$ for every
  $h > 0$, to $q e^{\lambda v}$ normalized when $G(s + h)/G(s) \to e^{-\lambda h}$ for every $h \ge
  0$, and to $q$ itself, no gain at all, when $G(s + h)/G(s) \to 1$ for every $h \ge 0$.
* `higher_bar_can_hurt`: in an example with a polynomial tail the probability of the good answer
  rises to $4/5$ at the threshold $1$, then falls back to $1/2$.

**Reading.** What a very high score proves depends on the tail of the error. When
$G(s + h)/G(s) \to 0$ for every $h > 0$, for strictly positive $q$ the conditional probability of a
maximizer tends to one as $t$ tends to infinity; when these ratios tend to $1$, a very high score
proves nothing on the answer; when they tend to $e^{-\lambda h}$, it amounts to the tilt
$e^{\lambda v}$. Nothing is claimed on errors that depend on the answer, on the best of $n$ answers
or on learned judges.

## Implementation notes

The tail $G$ is any positive function; it is assumed nonincreasing only where needed. The selected
law $q_t$ is defined for every real function $q$, and the theorems state the conditions on $q$.

## References

* L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model Overoptimization*, ICML 2023
  (not read; unverified): the loss of true reward when a policy is optimized against an imperfect
  reward model.
* T. Kwa, D. Thomas and A. Garriga-Alonso, *Catastrophic Goodhart: regularizing RLHF with KL
  divergence does not mitigate heavy-tailed reward misspecification*, NeurIPS 2024 (not read;
  unverified): optimization regularized by a Kullback–Leibler divergence when the errors of the
  reward are heavy-tailed.
-/

@[expose] public section

namespace Cslib.MachineLearning.VeryHighScores

open Finset Filter Topology

variable {Y : Type*} [Fintype Y]

/-- **Law of the answers selected by a threshold.** Let $Y$ be a finite set of answers with weights
$q(y)$ and values $v(y)$, let $G : \mathbb{R} \to \mathbb{R}$ be a tail and $t$ a threshold. The
selected law is

$$q_t(y) = \frac{q(y)\, G(t - v(y))}{\sum_z q(z)\, G(t - v(z))}.$$

When $q$ is a law and $G(s) > 0$ is the probability that an error independent of the answer is at
least $s$, $q_t$ is the law of the answer given that its score, $v(y)$ plus the error, is at least
$t$.

Source: introduced here. -/
noncomputable def selected (q v : Y → ℝ) (G : ℝ → ℝ) (t : ℝ) (y : Y) : ℝ :=
  q y * G (t - v y) / ∑ z, q z * G (t - v z)

/-! ### The mean value of the selected answers -/

/-- **For a law $q$ and a positive tail $G$, the selected law $q_t$ is a law; if $G$ is
nonincreasing, the mean value under $q_t$ is at least the mean value under $q$; and if
$G(s + d)/G(s)$ does not increase with $s$ for every $d \ge 0$, the mean value under $q_t$ does not
decrease with $t$.** Let $Y$ be a finite set of answers, $q : Y \to \mathbb{R}$ their probabilities,
$v : Y \to \mathbb{R}$ their true values and $G : \mathbb{R} \to \mathbb{R}$ a tail with $G(s) > 0$
for every $s$. For a threshold $t$ let $q_t(y) = q(y) G(t - v(y)) / \sum_z q(z) G(t - v(z))$. Assume
$q(y) \ge 0$ for every $y$ and $\sum_y q(y) = 1$. Then:

1. $q_t(y) \ge 0$ for every $t$ and $y$;
2. $\sum_y q_t(y) = 1$ for every $t$;
3. if $G$ is nonincreasing, then $\sum_y q(y) v(y) \le \sum_y q_t(y) v(y)$ for every $t$;
4. if $G(s' + d)/G(s') \le G(s + d)/G(s)$ whenever $s \le s'$ and $d \ge 0$, then
   $t \mapsto \sum_y q_t(y) v(y)$ is nondecreasing.

Source: derived here. The loss of true reward when a policy is optimized against an imperfect reward
model is the subject of L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model
Overoptimization*, ICML 2023 (not read; unverified). -/
theorem selected_mean {q v : Y → ℝ} {G : ℝ → ℝ} (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (hG : ∀ s, 0 < G s) :
    (∀ t y, 0 ≤ selected q v G t y) ∧ (∀ t, ∑ y, selected q v G t y = 1) ∧
    (Antitone G → ∀ t, ∑ y, q y * v y ≤ ∑ y, selected q v G t y * v y) ∧
    ((∀ s s' d, s ≤ s' → 0 ≤ d → G (s' + d) / G s' ≤ G (s + d) / G s) →
      Monotone fun t => ∑ y, selected q v G t y * v y) := by
  -- the normalizing sum is positive
  have hpos : ∀ t, 0 < ∑ z, q z * G (t - v z) := fun t => by
    obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := q)
      (by simp [hq1])
    exact lt_of_lt_of_le (mul_pos hy (hG _)) (single_le_sum (f := fun z => q z * G (t - v z))
      (fun z _ => mul_nonneg (hq z) (hG _).le) (mem_univ y))
  have hnn : ∀ t y, 0 ≤ selected q v G t y := fun t y =>
    div_nonneg (mul_nonneg (hq y) (hG _).le) (hpos t).le
  have hsum : ∀ t, ∑ y, selected q v G t y = 1 := fun t => by
    simp only [selected, ← sum_div]
    exact div_self (hpos t).ne'
  -- the selected mean as a reweighted mean
  have hmean : ∀ t, ∑ y, selected q v G t y * v y =
      (∑ y, q y * G (t - v y) * v y) / ∑ y, q y * G (t - v y) := fun t => by
    simp only [selected, div_mul_eq_mul_div, ← sum_div]
  refine ⟨hnn, hsum, fun hanti t => ?_, fun hratio t t' htt' => ?_⟩
  · exact (Cslib.Algorithms.Lean.MonotonePolicyImprovement.sum_mul_le_sum_reweight_mul
      q hq hq1 v (g := fun x => G (t - x)) (fun x => hG _)
      (fun a b hab => hanti (by linarith))).1
  · -- reweight the law at `t` by the ratio of the tails at `t'` and `t`
    set d := t' - t with hd
    have hd0 : 0 ≤ d := by linarith
    have hw := (Cslib.Algorithms.Lean.MonotonePolicyImprovement.sum_mul_le_sum_reweight_mul
      (selected q v G t) (hnn t) (hsum t) v (g := fun x => G (t - x + d) / G (t - x))
      (fun x => div_pos (hG _) (hG _))
      (fun a b hab => hratio (t - b) (t - a) d (by linarith) hd0)).1
    have e : ∀ y, t - v y + d = t' - v y := fun y => by rw [hd]; ring
    simp only [e, div_mul_eq_mul_div, ← sum_div] at hw
    refine hw.trans (le_of_eq ?_)
    have hc : ∀ y, selected q v G t y * (G (t' - v y) / G (t - v y)) =
        q y * G (t' - v y) / ∑ z, q z * G (t - v z) := fun y => by
      simp only [selected]
      have := hG (t - v y)
      field_simp
    simp only [hc, hmean]
    rw [← sum_div]
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [div_div_div_cancel_right₀ (hpos t).ne']

/-! ### Very high thresholds -/

-- The selected law as the threshold grows, when the ratios of the tail at distance `m - v z`
-- converge.
private lemma tendsto_selected {q v : Y → ℝ} {G : ℝ → ℝ} (hG : ∀ s, 0 < G s) {m : ℝ}
    (φ : ℝ → ℝ) (hφ : ∀ z, Tendsto (fun s => G (s + (m - v z)) / G s) atTop (𝓝 (φ (m - v z))))
    (hden : ∑ z, q z * φ (m - v z) ≠ 0) (y : Y) :
    Tendsto (fun t => selected q v G t y) atTop
      (𝓝 (q y * φ (m - v y) / ∑ z, q z * φ (m - v z))) := by
  have hshift : Tendsto (fun t : ℝ => t - m) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-m) tendsto_id
  have hr : ∀ z, Tendsto (fun t => G (t - v z) / G (t - m)) atTop (𝓝 (φ (m - v z))) := by
    intro z
    refine ((hφ z).comp hshift).congr fun t => ?_
    simp only [Function.comp]
    congr 2
    ring
  have hlim := ((hr y).const_mul (q y)).div (tendsto_finsetSum univ fun z _ =>
    (hr z).const_mul (q z)) hden
  refine hlim.congr fun t => ?_
  have h := hG (t - m)
  have e : ∑ c, q c * (G (t - v c) / G (t - m)) = (∑ c, q c * G (t - v c)) / G (t - m) := by
    rw [sum_div]
    exact sum_congr rfl fun c _ => by ring
  simp only [Pi.div_apply]
  rw [e, mul_div_assoc', div_div_div_cancel_right₀ h.ne']
  rfl

/-- **For positive weights $q$ and a positive tail $G$, as the threshold $t$ tends to infinity the
selected law $q_t$ tends to $q$ restricted to the answers of largest value and normalized if $G(s +
h)/G(s) \to 0$ for every $h > 0$, to $q(y) e^{\lambda v(y)}/\sum_z q(z) e^{\lambda v(z)}$ if $G(s +
h)/G(s) \to e^{-\lambda h}$ for every $h \ge 0$, and to $q$ if $q$ is a law and $G(s + h)/G(s) \to
1$ for every $h \ge 0$; for an exact exponential tail the tilted law is reached at every threshold
above the largest value.** Let $Y$ be a finite set of answers, $q : Y \to \mathbb{R}$ their
probabilities, $v : Y \to \mathbb{R}$ their true values and $G : \mathbb{R} \to \mathbb{R}$ a tail
with $G(s) > 0$ for every $s$. For a threshold $t$ let $q_t(y) = q(y) G(t - v(y)) / \sum_z q(z)
G(t - v(z))$. Assume $q(y) > 0$ for every $y$, and let $m$ be the largest value: $v(z) \le m$ for
every $z$, with equality for some $z$. Limits are taken as $s \to \infty$ and $t \to \infty$. Then:

1. if $G(s + h)/G(s) \to 0$ for every $h > 0$, then
   $q_t(y) \to q(y) \mathbf{1}\{v(y) = m\} / \sum_z q(z) \mathbf{1}\{v(z) = m\}$ for every $y$;
2. for every real $\lambda$, if $G(s + h)/G(s) \to e^{-\lambda h}$ for every $h \ge 0$, then
   $q_t(y) \to q(y) e^{\lambda v(y)} / \sum_z q(z) e^{\lambda v(z)}$ for every $y$;
3. if $\sum_y q(y) = 1$ and $G(s + h)/G(s) \to 1$ for every $h \ge 0$, then $q_t(y) \to q(y)$ for
   every $y$;
4. for every real $\lambda$, if $G(s) = e^{-\lambda s}$ for every $s \ge 0$, then
   $q_t(y) = q(y) e^{\lambda v(y)} / \sum_z q(z) e^{\lambda v(z)}$ for every $y$ and every $t$ with
   $v(z) \le t$ for all $z$.

Source: derived here. The loss of true reward when a policy is optimized against an imperfect reward
model is the subject of L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model
Overoptimization*, ICML 2023 (not read; unverified). For optimization regularized by a
Kullback–Leibler divergence rather than selection by a threshold, the failure to gain true value
when the errors of the reward are heavy-tailed is the subject of T. Kwa, D. Thomas and A.
Garriga-Alonso, *Catastrophic Goodhart: regularizing RLHF with KL divergence does not mitigate
heavy-tailed reward misspecification*, NeurIPS 2024 (not read; unverified). -/
theorem selected_tail_limits {q v : Y → ℝ} {G : ℝ → ℝ} (hq : ∀ y, 0 < q y)
    (hG : ∀ s, 0 < G s) {m : ℝ} (hm : ∀ z, v z ≤ m) (hmax : ∃ z, v z = m) :
    ((∀ h, 0 < h → Tendsto (fun s => G (s + h) / G s) atTop (𝓝 0)) → ∀ y,
      Tendsto (fun t => selected q v G t y) atTop
        (𝓝 (q y * (if v y = m then 1 else 0) / ∑ z, q z * (if v z = m then 1 else 0)))) ∧
    (∀ κ : ℝ, (∀ h, 0 ≤ h → Tendsto (fun s => G (s + h) / G s) atTop
        (𝓝 (Real.exp (-(κ * h))))) → ∀ y,
      Tendsto (fun t => selected q v G t y) atTop
        (𝓝 (q y * Real.exp (κ * v y) / ∑ z, q z * Real.exp (κ * v z)))) ∧
    (∑ y, q y = 1 → (∀ h, 0 ≤ h → Tendsto (fun s => G (s + h) / G s) atTop (𝓝 1)) → ∀ y,
      Tendsto (fun t => selected q v G t y) atTop (𝓝 (q y))) ∧
    ∀ κ : ℝ, (∀ s, 0 ≤ s → G s = Real.exp (-(κ * s))) → ∀ t, (∀ z, v z ≤ t) → ∀ y,
      selected q v G t y = q y * Real.exp (κ * v y) / ∑ z, q z * Real.exp (κ * v z) := by
  obtain ⟨z₀, hz₀⟩ := hmax
  have hgap : ∀ z, 0 ≤ m - v z := fun z => sub_nonneg.2 (hm z)
  refine ⟨fun hthin y => ?_, fun κ hexp y => ?_, fun hq1 hheavy y => ?_,
    fun κ hexact t ht y => ?_⟩
  · -- thin tails: the limit ratio is `1` at distance `0` and `0` beyond
    have hφ : ∀ z, Tendsto (fun s => G (s + (m - v z)) / G s) atTop
        (𝓝 (if m - v z = 0 then (1 : ℝ) else 0)) := by
      intro z
      by_cases h0 : m - v z = 0
      · simp only [h0, add_zero, ↓reduceIte]
        exact tendsto_const_nhds.congr fun s => (div_self (hG s).ne').symm
      · simp only [h0, ↓reduceIte]
        exact hthin _ (lt_of_le_of_ne (hgap z) (Ne.symm h0))
    have hden : ∑ z, q z * (if m - v z = 0 then (1 : ℝ) else 0) ≠ 0 := by
      refine (lt_of_lt_of_le ?_ (single_le_sum (f := fun z => q z *
        (if m - v z = 0 then (1 : ℝ) else 0)) (fun z _ => mul_nonneg (hq z).le
        (by split_ifs <;> norm_num)) (mem_univ z₀))).ne'
      simp [hz₀, hq z₀]
    have h := tendsto_selected hG (fun h => if h = 0 then (1 : ℝ) else 0) hφ hden y
    have e : ∀ z, (if m - v z = 0 then (1 : ℝ) else 0) = if v z = m then 1 else 0 := fun z => by
      by_cases hz : v z = m
      · simp [hz]
      · have : m - v z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
        simp [hz, this]
    simpa only [e] using h
  · -- exponential tails: the tilted law
    have hφ : ∀ z, Tendsto (fun s => G (s + (m - v z)) / G s) atTop
        (𝓝 (Real.exp (-(κ * (m - v z))))) := fun z => hexp _ (hgap z)
    have hden : ∑ z, q z * Real.exp (-(κ * (m - v z))) ≠ 0 :=
      (sum_pos (fun z _ => mul_pos (hq z) (Real.exp_pos _)) ⟨z₀, mem_univ _⟩).ne'
    have h := tendsto_selected hG (fun h => Real.exp (-(κ * h))) hφ hden y
    have e : ∀ z, Real.exp (-(κ * (m - v z))) = Real.exp (κ * v z) * Real.exp (-(κ * m)) :=
      fun z => by rw [← Real.exp_add]; ring_nf
    simp only [e, ← mul_assoc, ← sum_mul] at h
    rwa [mul_div_mul_right _ _ (Real.exp_pos _).ne'] at h
  · -- heavy tails: no change
    have hφ : ∀ z, Tendsto (fun s => G (s + (m - v z)) / G s) atTop
        (𝓝 ((fun _ => (1 : ℝ)) (m - v z))) := fun z => hheavy _ (hgap z)
    have hden : ∑ z, q z * (fun _ => (1 : ℝ)) (m - v z) ≠ 0 := by simp [hq1]
    have h := tendsto_selected hG (fun _ => (1 : ℝ)) hφ hden y
    simpa [hq1] using h
  · -- an exact exponential tail above the largest value
    have e : ∀ z, G (t - v z) = Real.exp (κ * v z) * Real.exp (-(κ * t)) := fun z => by
      rw [hexact _ (sub_nonneg.2 (ht z)), ← Real.exp_add]
      ring_nf
    simp only [selected, e, ← mul_assoc, ← sum_mul]
    rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-! ### A higher threshold can be worse -/

/-- **Tail of the example.** For a real number $s$, $G(s) = 1/(1 + \max(s, 0))^2$: it is $1$ for $s
\le 0$ and $(1 + s)^{-2}$ for $s \ge 0$.

Source: introduced here. -/
noncomputable def exampleTail (s : ℝ) : ℝ := 1 / (1 + max s 0) ^ 2

/-- **The tail of the example is positive.** For every real number $s$, $1/(1 + \max(s, 0))^2 > 0$.

Source: derived here. -/
theorem exampleTail_pos (s : ℝ) : 0 < exampleTail s := by
  unfold exampleTail
  have : 0 ≤ max s 0 := le_max_right s 0
  positivity

-- The tail of the example is nonincreasing.
private theorem exampleTail_antitone : Antitone exampleTail := fun a b hab => by
  unfold exampleTail
  have ha : 0 ≤ max a 0 := le_max_right a 0
  have hb : max a 0 ≤ max b 0 := max_le_max hab le_rfl
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- **The ratios of the tail of the example tend to one.** Let $G(s) = 1/(1 + \max(s, 0))^2$. For
every $h \ge 0$, $G(s + h)/G(s)$ tends to $1$ as $s \to \infty$.

Source: derived here. -/
theorem exampleTail_ratio (h : ℝ) (hh : 0 ≤ h) :
    Tendsto (fun s => exampleTail (s + h) / exampleTail s) atTop (𝓝 1) := by
  have hden : Tendsto (fun s : ℝ => 1 + s) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have hq : Tendsto (fun s : ℝ => h / (1 + s)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  have hlim : Tendsto (fun s : ℝ => (1 / (1 + h / (1 + s))) ^ 2) atTop
      (𝓝 ((1 / (1 + 0)) ^ 2)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.add hq) (by norm_num)).pow 2)
  norm_num at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨0, fun s hs => ?_⟩)
  have h1 : max (s + h) 0 = s + h := max_eq_left (by linarith)
  have h2 : max s 0 = s := max_eq_left hs
  simp only [exampleTail, h1, h2]
  have : 0 < 1 + s := by linarith
  field_simp
  ring

-- The probability of the good answer in the example.
private lemma example_formula (t : ℝ) :
    selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail t 1 =
      exampleTail (t - 1) / (exampleTail t + exampleTail (t - 1)) := by
  have h0 := exampleTail_pos t
  have h1 := exampleTail_pos (t - 1)
  simp only [selected, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero]
  field_simp

/-- **With two answers of values $0$ and $1$ and probabilities $1/2$, and the tail equal to $1$ for
$s \le 0$ and to $(1 + s)^{-2}$ for $s \ge 0$, the probability of the good answer given a score at
least $t$ is $(1 + t)^2/((1 + t)^2 + 1)$ for $0 \le t \le 1$ and $(1 + t)^2/((1 + t)^2 + t^2)$ for
$t \ge 1$: it increases strictly up to $4/5$ at $t = 1$, then decreases strictly and tends to
$1/2$.** Take two answers, of values $0$ and $1$, each of probability $1/2$, and the tail
$G(s) = 1/(1 + \max(s, 0))^2$. Let $p(t) = q_t(1)$ be the selected probability of the answer of
value $1$, where $q_t(y) = q(y) G(t - v(y)) / \sum_z q(z) G(t - v(z))$. Then:

1. $p(t) = (1 + t)^2/((1 + t)^2 + 1)$ for $0 \le t \le 1$;
2. $p(t) = (1 + t)^2/((1 + t)^2 + t^2)$ for $t \ge 1$;
3. $p(1) = 4/5$;
4. $p$ is strictly increasing on $[0, 1]$;
5. $p$ is strictly decreasing on $[1, \infty)$;
6. $p(t) \to 1/2$ as $t \to \infty$.

Source: derived here. The loss of true reward when a policy is optimized against an imperfect reward
model is the subject of L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model
Overoptimization*, ICML 2023 (not read; unverified). -/
theorem higher_bar_can_hurt :
    (∀ t, 0 ≤ t → t ≤ 1 → selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail t 1 =
      (1 + t) ^ 2 / ((1 + t) ^ 2 + 1)) ∧
    (∀ t, 1 ≤ t → selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail t 1 =
      (1 + t) ^ 2 / ((1 + t) ^ 2 + t ^ 2)) ∧
    selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail 1 1 = 4 / 5 ∧
    StrictMonoOn (fun t => selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail t 1)
      (Set.Icc 0 1) ∧
    StrictAntiOn (fun t => selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail t 1)
      (Set.Ici 1) ∧
    Tendsto (fun t => selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] exampleTail t 1) atTop
      (𝓝 (1 / 2)) := by
  have hlow : ∀ t, 0 ≤ t → t ≤ 1 → selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1]
      exampleTail t 1 = (1 + t) ^ 2 / ((1 + t) ^ 2 + 1) := by
    intro t h0 h1
    rw [example_formula]
    have e1 : max (t - 1) 0 = 0 := max_eq_right (by linarith)
    have e2 : max t 0 = t := max_eq_left h0
    simp only [exampleTail, e1, e2]
    have : 0 < 1 + t := by linarith
    field_simp
    ring
  have hhigh : ∀ t, 1 ≤ t → selected (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1]
      exampleTail t 1 = (1 + t) ^ 2 / ((1 + t) ^ 2 + t ^ 2) := by
    intro t h1
    rw [example_formula]
    have e1 : max (t - 1) 0 = t - 1 := max_eq_left (by linarith)
    have e2 : max t 0 = t := max_eq_left (by linarith)
    simp only [exampleTail, e1, e2]
    have : 0 < 1 + t := by linarith
    have : 0 < t := by linarith
    field_simp
    ring
  refine ⟨hlow, hhigh, ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, ?_⟩
  · rw [hhigh 1 le_rfl]
    norm_num
  · simp only [Set.mem_Icc] at ha hb
    simp only [hlow a ha.1 ha.2, hlow b hb.1 hb.2]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · simp only [Set.mem_Ici] at ha hb
    simp only [hhigh a ha, hhigh b hb]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hab2 : (0 : ℝ) < a + b + 2 * a * b := by nlinarith
    nlinarith [mul_pos (by linarith : (0 : ℝ) < b - a) hab2]
  · -- the tail is heavy, so the selected law tends to the unselected one
    have h := (selected_tail_limits (q := fun _ : Fin 2 => (1 / 2 : ℝ)) (v := ![0, 1])
      (G := exampleTail) (fun _ => by norm_num) exampleTail_pos (m := 1)
      (fun z => by fin_cases z <;> norm_num) ⟨1, rfl⟩).2.2.1 (by norm_num) exampleTail_ratio 1
    exact h

end Cslib.MachineLearning.VeryHighScores
