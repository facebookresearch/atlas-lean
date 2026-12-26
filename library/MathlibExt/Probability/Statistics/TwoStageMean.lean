/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean of a two-stage sample and its best allocation under a cost

`n` units are drawn independently from a finite set with weights `ν`, then `m` observations are
drawn independently for each unit `x`, with weights `κ(x, ·)` on a finite set of outcomes, each
outcome `y` having the value `v(y)`. The weights are real numbers of sum one (probabilities when
nonnegative). `M` is the mean of the `nm` observed values. For a unit `x`, `p(x)` and `s(x)` are
the mean and the variance of an observation; `J` is the mean of `p`, `B` the variance of `p`
between the units and `W` the mean of `s` within them.

* `expectation_variance_twoStageMean`: for `n, m ≥ 1`, `E M = J` and
  `Var M = (B + W/m)/n`; when every value is `0` or `1`, `s(x) = p(x)(1 - p(x))` and
  `B + W = J(1 - J)`.
* `le_variance_of_cost_le`: for real numbers `a, b, B, W ≥ 0` and real `n, m > 0` with
  `n(a + mb) ≤ K`, `(B + W/m)/n ≥ (√(aB) + √(bW))²/K`; when `B + W > 0` and `K > 0`, equality holds
  exactly when `n(a + mb) = K` and `bBm² = aW`; when `a, b, B, W, K > 0` the bound is attained at
  `m* = √(aW/(bB))` and `n* = K/(a + m* b)`; when only the observations count, that is for `m ≥ 1`
  and `nmb ≤ K`, `(B + W/m)/n ≥ (B + W)b/K`, with equality exactly when `m = 1` and `nb = K` if
  `B, b > 0`.

**Reading: many questions with one answer each, or few questions with many answers.** To measure
how often a model is right, one draws `n` questions independently from their law and samples `m`
answers for each, marked right (`1`) or wrong (`0`); then `J` is the accuracy to estimate,
`s(x) = p(x)(1 - p(x))` and `B + W = J(1 - J)`. A question costs `a` (writing and checking it) and
an answer `b`, so `n` questions with `m` answers cost `n(a + mb)`, at most a budget `K`. For
`a, b, B, W, K > 0` the best real number of answers per question is `m* = √(aW/(bB))`. The bound is
proved for real numbers `n` and `m`; for whole numbers it is still a lower bound, which need not be
attained. When questions cost nothing and an answer costs `b > 0`, one answer per question is best
among the real numbers `m ≥ 1`, with variance at least `J(1 - J)b/K` for right or wrong answers.
For a fixed list of `n` questions, each used once, the variance of `M` is the mean of `s` over the
list divided by `nm`: only the within-unit variance matters, and `M` estimates the accuracy on the
list rather than `J` (not formalized).

Across units, `M` is the mean of `n` independent copies of the mean `U` of the observations of one
unit, so its variance is that of `U` divided by `n`; within a unit, the mean of `m` independent
observations has variance `s(x)/m`, and `Var U = W/m + B`. For `K > 0` the cost bound follows from
`(B + W/m)(a + mb) - (√(aB) + √(bW))² = (m√(bB) - √(aW))²/m` and `1/n ≥ (a + mb)/K`; for `K = 0`
the bound is read as `0`.

## References

* W. G. Cochran, *Sampling Techniques*, 3rd edition, Wiley, 1977 (not read; unverified)
-/

@[expose] public section

open Finset
open MathlibExt.Probability.FiniteProbability (expectation variance)

namespace MathlibExt.Probability.Statistics.TwoStageMean

open MathlibExt.Probability.FiniteProbability (sampleMean sampleMean_eq_sum_div sum_pi_prod_eq_one
  expectation_pi_eval expectation_pi_eval_mul_eval expectation_sampleMean variance_eq_sub
  expectation_const_mul expectation_sum expectation_add expectation_sub expectation_const)

-- The variance of the mean of an i.i.d. sample of size `n` from a finite weight summing to `1`
-- is the variance of one draw divided by `n`. Nonnegativity of the weight is not needed.
private theorem variance_pi_sampleMean {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {p : α → ℝ} (hp : ∑ a, p a = 1) (X : α → ℝ) :
    variance (fun ω : ι → α => ∏ i, p (ω i)) (fun ω => sampleMean fun i => X (ω i)) =
      variance p X / Fintype.card ι := by
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hP : ∑ ω : ι → α, ∏ i, p (ω i) = 1 := sum_pi_prod_eq_one hp
  have hij : ∀ i j : ι, expectation (fun ω : ι → α => ∏ k, p (ω k)) (fun ω => X (ω i) * X (ω j)) =
      expectation p X * expectation p X + if i = j then variance p X else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [expectation_pi_eval hp i fun a => X a * X a, variance_eq_sub hp]
      simp only [sq, ite_true]
      ring
    · rw [expectation_pi_eval_mul_eval hp h X X]
      simp [h]
  have hsq : (fun ω : ι → α => (sampleMean fun i => X (ω i)) ^ 2) = fun ω =>
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, X (ω i) * X (ω j) := by
    funext ω
    rw [sampleMean_eq_sum_div, div_pow, sq, Finset.sum_mul_sum]
    field_simp
  rw [variance_eq_sub hP, expectation_sampleMean hp, hsq, expectation_const_mul,
    expectation_sum]
  simp_rw [expectation_sum, hij]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp
  ring

-- An expectation under the unit weight `ν x ∏ⱼ κ x (y j)`: first over the outcomes of the unit,
-- then over the unit.
private theorem expectation_unit {α β : Type*} [Fintype α] [Fintype β] {m : ℕ} (ν : α → ℝ)
    (κ : α → β → ℝ) (f : α × (Fin m → β) → ℝ) :
    expectation (fun z : α × (Fin m → β) ↦ ν z.1 * ∏ j, κ z.1 (z.2 j)) f =
      expectation ν fun x ↦ expectation (fun y : Fin m → β ↦ ∏ j, κ x (y j)) fun y ↦ f (x, y) := by
  simp only [expectation, Fintype.sum_prod_type, mul_sum, mul_assoc]


/-- **The mean of $m$ observations for each of $n$ independent units is unbiased and has variance
$(B + W/m)/n$, with $B$ the variance between the units and $W$ the mean variance within them; for
observations equal to $0$ or $1$, $B + W = J(1 - J)$, with $J$ the mean of an observation.** Let
$\alpha$ be a finite set of units and $\beta$ a finite set of outcomes, each outcome $y$ with a
real value $v(y)$. Let $\nu$ be real weights on the units with sum $1$ and, for every unit $x$, let
$\kappa(x, \cdot)$ be real weights on the outcomes with sum $1$; they are probability distributions
when they are nonnegative, which is not needed. The sample is drawn in two stages: $n \ge 1$ units
$x_1, \dots, x_n$ independently with the weights $\nu$, then for every unit $x_i$, $m \ge 1$
outcomes $y_{i1}, \dots, y_{im}$ independently with the weights $\kappa(x_i, \cdot)$. So a sample
$\omega$ has the weight $P(\omega) = \prod_{i} \nu(x_i) \prod_{j} \kappa(x_i, y_{ij})$, and
expectations and variances under $P$ are the corresponding weighted sums. Let
$M(\omega) = \frac{1}{nm} \sum_{i, j} v(y_{ij})$ be the mean of the $nm$ observed values. For a
unit $x$ let $p(x) = \sum_y \kappa(x, y) v(y)$ and $s(x) = \sum_y \kappa(x, y) (v(y) - p(x))^2$ be
the mean and the variance of an observation, and let $J = \sum_x \nu(x) p(x)$,
$B = \sum_x \nu(x) (p(x) - J)^2$ (the variance between the units) and $W = \sum_x \nu(x) s(x)$ (the
mean variance within them).

1. The expectation of $M$ under $P$ is $J$.
2. The variance of $M$ under $P$ is $(B + W/m)/n$.
3. If every value $v(y)$ is $0$ or $1$, that is $v(y)^2 = v(y)$, then $s(x) = p(x)(1 - p(x))$ for
   every unit $x$, and $B + W = J(1 - J)$.

To measure how often a model is right, the units are questions and the observations are answers
marked right ($1$) or wrong ($0$); then $J$ is the accuracy that $M$ estimates.

Source: derived here. Background: W. G. Cochran, *Sampling Techniques*, 3rd edition, Wiley, 1977
(not read; unverified). -/
theorem expectation_variance_twoStageMean {α β : Type*} [Fintype α] [Fintype β] {ν : α → ℝ}
    {κ : α → β → ℝ} (hν : ∑ x, ν x = 1) (hκ : ∀ x, ∑ y, κ x y = 1) (v : β → ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {P M : (Fin n → α × (Fin m → β)) → ℝ}
    (hP : ∀ ω, P ω = ∏ i, (ν (ω i).1 * ∏ j, κ (ω i).1 ((ω i).2 j)))
    (hM : ∀ ω, M ω = (∑ i, ∑ j, v ((ω i).2 j)) / (n * m)) {p s : α → ℝ}
    (hp : ∀ x, p x = expectation (κ x) v) (hs : ∀ x, s x = variance (κ x) v) :
    expectation P M = expectation ν p ∧
    variance P M = (variance ν p + expectation ν s / m) / n ∧
    ((∀ y, v y ^ 2 = v y) → (∀ x, s x = p x * (1 - p x)) ∧
      variance ν p + expectation ν s = expectation ν p * (1 - expectation ν p)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  -- The unit weight and the mean of the outcomes of a unit.
  set P₁ : α × (Fin m → β) → ℝ := fun z ↦ ν z.1 * ∏ j, κ z.1 (z.2 j) with hP₁
  set U : α × (Fin m → β) → ℝ := fun z ↦ sampleMean fun j ↦ v (z.2 j) with hU
  have hκm : ∀ x, ∑ y : Fin m → β, ∏ j, κ x (y j) = 1 := fun x ↦ sum_pi_prod_eq_one (hκ x)
  have hP₁1 : ∑ z, P₁ z = 1 := by
    have := expectation_unit (m := m) ν κ fun _ ↦ 1
    simp only [expectation, mul_one, hκm, hν] at this
    exact this
  have hPe : P = fun ω ↦ ∏ i, P₁ (ω i) := funext hP
  have hMe : M = fun ω ↦ sampleMean fun i ↦ U (ω i) := by
    funext ω
    rw [hM, sampleMean_eq_sum_div]
    simp only [hU, sampleMean_eq_sum_div, Fintype.card_fin, ← sum_div]
    field_simp
  -- Moments of the mean of the outcomes of one unit.
  have hEU : ∀ x, expectation (fun y : Fin m → β ↦ ∏ j, κ x (y j))
      (fun y ↦ sampleMean fun j ↦ v (y j)) = p x := fun x ↦ by
    rw [expectation_sampleMean (hκ x), hp]
  have hEU2 : ∀ x, expectation (fun y : Fin m → β ↦ ∏ j, κ x (y j))
      (fun y ↦ (sampleMean fun j ↦ v (y j)) ^ 2) = s x / m + p x ^ 2 := fun x ↦ by
    have h := variance_pi_sampleMean (ι := Fin m) (hκ x) v
    rw [variance_eq_sub (hκm x), expectation_sampleMean (hκ x), Fintype.card_fin] at h
    rw [hs, hp]
    linarith
  have hE₁ : expectation P₁ U = expectation ν p := by
    rw [hP₁, expectation_unit]
    exact congrArg _ (funext hEU)
  have hV₁ : variance P₁ U = variance ν p + expectation ν s / m := by
    rw [variance_eq_sub hP₁1, hE₁, hP₁, expectation_unit, variance_eq_sub hν]
    simp only [hU, hEU2]
    have hdiv : expectation ν (fun x ↦ s x / m) = expectation ν s / m := by
      simp only [expectation, mul_div_assoc', sum_div]
    rw [expectation_add, hdiv]
    ring
  refine ⟨?_, ?_, fun h01 ↦ ?_⟩
  · rw [hPe, hMe, expectation_sampleMean hP₁1, hE₁]
  · rw [hPe, hMe, variance_pi_sampleMean hP₁1, hV₁, Fintype.card_fin]
  · -- Outcomes with values `0` and `1`: `E[v²] = E[v]`.
    have hsx : ∀ x, s x = p x * (1 - p x) := fun x ↦ by
      rw [hs, hp, variance_eq_sub (hκ x)]
      simp only [h01]
      ring
    refine ⟨hsx, ?_⟩
    rw [variance_eq_sub hν, show s = fun x ↦ p x * (1 - p x) from funext hsx]
    simp only [expectation, mul_sub, mul_one, sum_sub_distrib, sq]
    ring

-- The gap between the variance at cost `n (a + m b) ≤ K` and the bound, written as two
-- nonnegative terms: the unspent budget and a square. Here `s, t, u, z` stand for
-- `√(a B), √(b W), √(b B), √(a W)`.
private theorem gap_identity {a b B W n m K s t u z : ℝ} (hn : n ≠ 0) (hm : m ≠ 0) (hK : K ≠ 0)
    (hs : s ^ 2 = a * B) (ht : t ^ 2 = b * W) (hu : u ^ 2 = b * B) (hz : z ^ 2 = a * W)
    (huz : u * z = s * t) :
    (B + W / m) / n - (s + t) ^ 2 / K =
      (B + W / m) * (K - n * (a + m * b)) / (n * K) + (m * u - z) ^ 2 / (m * K) := by
  field_simp
  linear_combination (-(n * m)) * hs - (n * m) * ht - (n * m ^ 2) * hu - n * hz + (2 * n * m) * huz

-- The same identity with the square roots.
private theorem variance_sub_bound {a b B W n m K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hn : 0 < n) (hm : 0 < m) (hK : 0 < K) :
    (B + W / m) / n - (√(a * B) + √(b * W)) ^ 2 / K =
      (B + W / m) * (K - n * (a + m * b)) / (n * K) +
        (m * √(b * B) - √(a * W)) ^ 2 / (m * K) := by
  refine gap_identity hn.ne' hm.ne' hK.ne' (Real.sq_sqrt (mul_nonneg ha hB))
    (Real.sq_sqrt (mul_nonneg hb hW)) (Real.sq_sqrt (mul_nonneg hb hB))
    (Real.sq_sqrt (mul_nonneg ha hW)) ?_
  rw [← Real.sqrt_mul (mul_nonneg hb hB), ← Real.sqrt_mul (mul_nonneg ha hB)]
  ring_nf

/-- **For a cost $a$ per unit and $b$ per observation and a total cost at most $K$, the variance
$(B + W/m)/n$ is at least $(\sqrt{aB} + \sqrt{bW})^2/K$, a bound attained at $m = \sqrt{aW/(bB)}$
when $a, b, B, W, K > 0$; when only the observations cost something, no real number $m \ge 1$ of
observations for each unit is better than one.** Let $a, b, B, W \ge 0$ be real numbers; a fraction
with denominator $0$ is read as $0$.

1. For real numbers $n, m > 0$ and $K$ with $n(a + mb) \le K$:
   $(\sqrt{aB} + \sqrt{bW})^2/K \le (B + W/m)/n$.
2. If moreover $B + W > 0$ and $K > 0$, equality holds in item 1 exactly when $n(a + mb) = K$ and
   $bBm^2 = aW$.
3. If $a, b, B, W > 0$ and $K > 0$, then $m^* = \sqrt{aW/(bB)}$ and $n^* = K/(a + m^* b)$ are
   positive, $n^*(a + m^* b) = K$ and $(B + W/m^*)/n^* = (\sqrt{aB} + \sqrt{bW})^2/K$.
4. When only the cost of the observations counts, for real numbers $n > 0$, $m \ge 1$ and $K$ with
   $nmb \le K$: $(B + W)b/K \le (B + W/m)/n$; if moreover $B > 0$ and $b > 0$, equality holds
   exactly when $m = 1$ and $nb = K$.

In the reading of the two-stage mean, $(B + W/m)/n$ is the variance of the mean accuracy measured on
$n$ questions with $m$ answers each, $a$ is the cost of a question, $b$ the cost of an answer and
$K$ the budget.

Source: derived here. Background: W. G. Cochran, *Sampling Techniques*, 3rd edition, Wiley, 1977
(not read; unverified). -/
theorem le_variance_of_cost_le {a b B W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hW : 0 ≤ W) :
    (∀ n m K : ℝ, 0 < n → 0 < m → n * (a + m * b) ≤ K →
      (√(a * B) + √(b * W)) ^ 2 / K ≤ (B + W / m) / n) ∧
    (0 < B + W → ∀ n m K : ℝ, 0 < n → 0 < m → 0 < K → n * (a + m * b) ≤ K →
      ((B + W / m) / n = (√(a * B) + √(b * W)) ^ 2 / K ↔
        n * (a + m * b) = K ∧ b * B * m ^ 2 = a * W)) ∧
    (0 < a → 0 < b → 0 < B → 0 < W → ∀ K : ℝ, 0 < K →
      0 < √(a * W / (b * B)) ∧ 0 < K / (a + √(a * W / (b * B)) * b) ∧
      K / (a + √(a * W / (b * B)) * b) * (a + √(a * W / (b * B)) * b) = K ∧
      (B + W / √(a * W / (b * B))) / (K / (a + √(a * W / (b * B)) * b)) =
        (√(a * B) + √(b * W)) ^ 2 / K) ∧
    (∀ n m K : ℝ, 0 < n → 1 ≤ m → n * m * b ≤ K →
      (B + W) * b / K ≤ (B + W / m) / n ∧
      (0 < B → 0 < b → ((B + W / m) / n = (B + W) * b / K ↔ m = 1 ∧ n * b = K))) := by
  -- The bound at a positive budget, and the equality case.
  have hgap := fun {n m K : ℝ} (hn : 0 < n) (hm : 0 < m) (hK : 0 < K) ↦
    variance_sub_bound (n := n) (m := m) (K := K) ha hb hB hW hn hm hK
  have hpos : ∀ {n m K : ℝ}, 0 < n → 0 < m → 0 < K → n * (a + m * b) ≤ K →
      0 ≤ (B + W / m) * (K - n * (a + m * b)) / (n * K) ∧
        0 ≤ (m * √(b * B) - √(a * W)) ^ 2 / (m * K) := fun hn hm hK hc ↦
    ⟨div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity),
      div_nonneg (sq_nonneg _) (by positivity)⟩
  have h1 : ∀ n m K : ℝ, 0 < n → 0 < m → n * (a + m * b) ≤ K →
      (√(a * B) + √(b * W)) ^ 2 / K ≤ (B + W / m) / n := by
    intro n m K hn hm hc
    rcases (show 0 ≤ K by nlinarith [mul_nonneg hm.le hb]).eq_or_lt with hK | hK
    · rw [← hK, div_zero]; positivity
    · have := hgap hn hm hK
      have := hpos hn hm hK hc
      linarith
  have h2 : 0 < B + W → ∀ n m K : ℝ, 0 < n → 0 < m → 0 < K → n * (a + m * b) ≤ K →
      ((B + W / m) / n = (√(a * B) + √(b * W)) ^ 2 / K ↔
        n * (a + m * b) = K ∧ b * B * m ^ 2 = a * W) := by
    intro hBW n m K hn hm hK hc
    have hg := hgap hn hm hK
    obtain ⟨p1, p2⟩ := hpos hn hm hK hc
    have hBWm : 0 < B + W / m := by
      rcases hB.eq_or_lt with h | h
      · subst h; have : 0 < W := by linarith
        simp only [zero_add]; positivity
      · positivity
    constructor
    · intro heq
      have e1 : (B + W / m) * (K - n * (a + m * b)) / (n * K) = 0 := by linarith
      have e2 : (m * √(b * B) - √(a * W)) ^ 2 / (m * K) = 0 := by linarith
      rw [div_eq_zero_iff, mul_eq_zero] at e1
      rw [div_eq_zero_iff, sq_eq_zero_iff] at e2
      refine ⟨?_, ?_⟩
      · rcases e1 with (e | e) | e
        · exact absurd e hBWm.ne'
        · linarith
        · exact absurd e (by positivity)
      · rcases e2 with e | e
        · have hmu : m * √(b * B) = √(a * W) := by linarith
          have := congrArg (· ^ 2) hmu
          simp only [mul_pow, Real.sq_sqrt (mul_nonneg hb hB),
            Real.sq_sqrt (mul_nonneg ha hW)] at this
          linarith
        · exact absurd e (by positivity)
    · rintro ⟨hcost, hm2⟩
      have hmu : m * √(b * B) = √(a * W) := by
        rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg m), show m ^ 2 * (b * B) = a * W by
          linarith]
      have e1 : (B + W / m) * (K - n * (a + m * b)) / (n * K) = 0 := by
        rw [hcost, sub_self, mul_zero, zero_div]
      have e2 : (m * √(b * B) - √(a * W)) ^ 2 / (m * K) = 0 := by
        rw [hmu, sub_self]; ring
      linarith
  refine ⟨h1, h2, fun ha0 hb0 hB0 hW0 K hK ↦ ?_, fun n m K hn hm1 hc ↦ ?_⟩
  · -- The optimum `m* = √(a W / (b B))` and `n* = K / (a + m* b)`.
    set m₀ := √(a * W / (b * B)) with hm₀
    have hm₀p : 0 < m₀ := Real.sqrt_pos.2 (by positivity)
    have hden : 0 < a + m₀ * b := by positivity
    have hn₀p : 0 < K / (a + m₀ * b) := div_pos hK hden
    have hcost : K / (a + m₀ * b) * (a + m₀ * b) = K := div_mul_cancel₀ K hden.ne'
    refine ⟨hm₀p, hn₀p, hcost, ?_⟩
    have hsq : b * B * m₀ ^ 2 = a * W := by
      rw [hm₀, Real.sq_sqrt (by positivity)]
      field_simp
    exact (h2 (by positivity) _ _ K hn₀p hm₀p hK hcost.le).2 ⟨hcost, hsq⟩
  · -- Only the observations cost something: compare with `m = 1` at the full budget.
    have hm : 0 < m := by linarith
    have hstep : (B + W) * b ≤ (B + W / m) * (m * b) := by
      have : (B + W / m) * (m * b) = (B * m + W) * b := by field_simp
      rw [this]
      nlinarith [mul_nonneg hB hb]
    rcases (show 0 ≤ K by nlinarith [mul_nonneg hm.le hb]).eq_or_lt with hK | hK
    · refine ⟨by rw [← hK, div_zero]; positivity, fun hB0 hb0 ↦ ?_⟩
      have : 0 < n * m * b := by positivity
      linarith
    · have hle : (B + W / m) * (m * b) / K ≤ (B + W / m) / n := by
        rw [div_le_div_iff₀ hK hn]
        have : 0 ≤ B + W / m := by positivity
        nlinarith
      refine ⟨(div_le_div_of_nonneg_right hstep hK.le).trans hle, fun hB0 hb0 ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
      · have e1 : (B + W) * b / K = (B + W / m) * (m * b) / K := le_antisymm
          (div_le_div_of_nonneg_right hstep hK.le) (heq ▸ hle)
        have e2 : (B + W / m) * (m * b) / K = (B + W / m) / n := le_antisymm hle (by linarith)
        rw [div_left_inj₀ hK.ne'] at e1
        have hm1' : m = 1 := by
          have : (B + W / m) * (m * b) = (B * m + W) * b := by field_simp
          rw [this] at e1
          have : B * b * (m - 1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h (by positivity)
          · linarith
        subst hm1'
        refine ⟨rfl, ?_⟩
        rw [div_eq_div_iff hK.ne' hn.ne'] at e2
        have hpos' : 0 < B + W / 1 := by positivity
        nlinarith
      · rintro ⟨rfl, hnb⟩
        rw [← hnb]
        field_simp

end MathlibExt.Probability.Statistics.TwoStageMean
