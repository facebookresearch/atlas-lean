/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MonteCarloRate
public import Mathlib.Probability.Independence.Integration

/-! # A judge who must choose

A judge compares two answers. It may be allowed to say that it sees no difference, or it may be told
to choose always: then, when it sees no difference, it names an answer by a coin independent of the
outcome. Which instruction needs fewer comparisons to find the better answer, and what does a habit
in doubt do?

The outcome $D$ of a comparison is $1$ (first answer better), $-1$ (second answer better) or $0$ (no
difference), with probabilities $w$, $l$ and $t$, and $d = w - l$. The forced report $D'$ is $D$
when $D \ne 0$, and a coin with values $1$ and $-1$, independent of $D$ and showing $1$ with
probability $b$, when $D = 0$.

* `forced`: the forced report.
* `forced_moments`: for a coin independent of the outcome, $D$ has mean $d$ and variance
  $1 - t - d^2$, and $D'$ has mean $d + t(2b - 1)$ and variance $1 - (d + t(2b - 1))^2$; for a fair
  coin the means agree and the variance grows by $t$.
* `variance_average_forced`: for $n \ge 1$ comparisons with independent outcomes and independent
  forced reports, each with a fair coin independent of its outcome, the averages have the variances
  $(1 - t - d^2)/n$ and $(1 - d^2)/n$.
* `forced_comparisons`: for $t \ge 0$ and $d^2 + t < 1$, $m$ forced comparisons reach the variance
  of $n$ unforced ones exactly when $m \ge n(1 - d^2)/(1 - t - d^2)$, a factor of at least
  $1/(1 - t)$, with equality exactly when $d = 0$ or $t = 0$.
* `mean_forced_both_orders`: with coins independent of the outcome, the habit turns the sign of the
  mean round exactly when $t(2b - 1)$ has the sign opposite to $d$ and a larger absolute value; with
  opposite signs and equal absolute values the mean is $0$; and judging in both orders with the same
  habit gives the mean $d$ back.
* `share_of_decided`: for $w + l + t = 1$ and $t < 1$, the share $w/(w + l)$ of wins among the
  decided comparisons exceeds $1/2$ by $d/(2(1 - t))$, and the half-win rate $w + t/2$ exceeds it by
  $d/2$.

**Reading.** Let the judge say that it sees no difference: forcing a choice by a fair coin
independent of the outcome keeps the mean and adds the share $t$ of undecided comparisons to the
variance, so that at least $1/(1 - t)$ times as many comparisons are needed for the same variance,
at least twice as many when half of the comparisons are undecided. A habit in doubt, with coins
independent of the outcome, adds the error $t(2b - 1)$ to the mean, which no number of comparisons
removes; judging every pair in both orders with the same habit removes it, when the outcome in the
other order is the opposite of the outcome in the first. If a report of wins without ties is wanted,
counting ties as half wins keeps the lead $d/2$, while dropping the undecided comparisons stretches
it by $1/(1 - t)$. When $t + d^2 = 1$ the outcome is certain (not formalized). It is always no
difference ($t = 1$), where the unforced average has variance $0$, while the average of $m$ forced
reports has variance $4b(1 - b)/m$, $1/m$ for a fair coin, so that no number of forced comparisons
reaches it when $0 < b < 1$; a constant coin ($b \in \{0, 1\}$) gives variance $0$ but the mean
$\pm 1$ instead of $0$. Or it is always the same answer ($t = 0$), where both variances are $0$. Not
claimed: anything about a judge that still sees something when it must choose (its forced answer
then carries information), that the judge is right when it sees no difference, tests or confidence
levels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Statistics.ForcedChoice

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Forced report.** For real functions $D$ and $C$ on a set $\Omega$, the forced report is
$C(\omega)$ where $D(\omega) = 0$ and $D(\omega)$ elsewhere. When $D$ is the outcome of a comparison
of two answers, $1$ for the first, $-1$ for the second and $0$ for no difference, and $C$ a coin
with values $1$ and $-1$, it is the report of a judge who must choose and names an answer by the
coin when it sees no difference.

Source: introduced here. -/
noncomputable def forced (D C : Ω → ℝ) : Ω → ℝ := fun ω ↦ if D ω = 0 then C ω else D ω

/-! ### Means and variances -/

-- The mean of the indicator of a level set of a measurable function.
private theorem integral_ite_eq {X : Ω → ℝ} (hX : Measurable X) (a : ℝ) :
    ∫ ω, (if X ω = a then (1 : ℝ) else 0) ∂μ = μ.real {ω | X ω = a} := by
  have h : (fun ω ↦ if X ω = a then (1 : ℝ) else 0) = {ω | X ω = a}.indicator 1 := by
    funext ω
    simp [Set.indicator_apply]
  rw [h]
  exact integral_indicator_one (hX (measurableSet_singleton a))

-- A measurable function bounded by `1` is integrable on a probability space.
private theorem integrable_of_abs_le_one [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (h : ∀ ω, |X ω| ≤ 1) : Integrable X μ :=
  Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    simpa [Real.norm_eq_abs] using h ω)

-- A measurable function bounded by `1` is square integrable on a probability space.
private theorem memLp_two_of_abs_le_one [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (h : ∀ ω, |X ω| ≤ 1) : MemLp X 2 μ :=
  MemLp.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    simpa [Real.norm_eq_abs] using h ω)

-- The three level sets of a comparison have total probability `1`.
private theorem sum_levels [IsProbabilityMeasure μ] {D : Ω → ℝ} (hDm : Measurable D)
    (hD : ∀ ω, D ω = 1 ∨ D ω = 0 ∨ D ω = -1) :
    μ.real {ω | D ω = 1} + μ.real {ω | D ω = -1} + μ.real {ω | D ω = 0} = 1 := by
  have h1 := integral_ite_eq (μ := μ) hDm 1
  have h2 := integral_ite_eq (μ := μ) hDm (-1)
  have h3 := integral_ite_eq (μ := μ) hDm 0
  have hsum : ∀ ω, ((if D ω = 1 then (1 : ℝ) else 0) + (if D ω = -1 then 1 else 0)) +
      (if D ω = 0 then 1 else 0) = 1 := fun ω ↦ by
    rcases hD ω with h | h | h <;> simp [h] <;> norm_num
  have hi : ∀ a : ℝ, Integrable (fun ω ↦ if D ω = a then (1 : ℝ) else 0) μ := fun a ↦
    integrable_of_abs_le_one ((measurable_const.ite (hDm (measurableSet_singleton a))
      measurable_const)) fun ω ↦ by split_ifs <;> simp
  have hone : ∫ ω, (((if D ω = 1 then (1 : ℝ) else 0) + (if D ω = -1 then 1 else 0)) +
      (if D ω = 0 then 1 else 0)) ∂μ = 1 := by
    simp only [hsum, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have h12 : Integrable (fun ω ↦ (if D ω = 1 then (1 : ℝ) else 0) +
      (if D ω = -1 then 1 else 0)) μ := (hi 1).add (hi (-1))
  rw [integral_add h12 (hi 0), integral_add (hi 1) (hi (-1))] at hone
  rw [← h1, ← h2, ← h3]
  exact hone

-- The mean and the mean square of a comparison.
private theorem integral_comparison [IsProbabilityMeasure μ] {D : Ω → ℝ} (hDm : Measurable D)
    (hD : ∀ ω, D ω = 1 ∨ D ω = 0 ∨ D ω = -1) :
    μ[D] = μ.real {ω | D ω = 1} - μ.real {ω | D ω = -1} ∧
      μ[D ^ 2] = μ.real {ω | D ω = 1} + μ.real {ω | D ω = -1} := by
  have hi : ∀ a : ℝ, Integrable (fun ω ↦ if D ω = a then (1 : ℝ) else 0) μ := fun a ↦
    integrable_of_abs_le_one ((measurable_const.ite (hDm (measurableSet_singleton a))
      measurable_const)) fun ω ↦ by split_ifs <;> simp
  have e1 : ∀ ω, D ω = (if D ω = 1 then (1 : ℝ) else 0) - (if D ω = -1 then 1 else 0) := by
    intro ω
    rcases hD ω with h | h | h <;> simp [h] <;> norm_num
  have e2 : ∀ ω, (D ^ 2) ω =
      (if D ω = 1 then (1 : ℝ) else 0) + (if D ω = -1 then 1 else 0) := by
    intro ω
    rcases hD ω with h | h | h <;> simp [h] <;> norm_num
  constructor
  · rw [integral_congr_ae (ae_of_all _ e1), integral_sub (hi 1) (hi (-1)), integral_ite_eq hDm,
      integral_ite_eq hDm]
  · rw [integral_congr_ae (ae_of_all _ e2), integral_add (hi 1) (hi (-1)), integral_ite_eq hDm,
      integral_ite_eq hDm]

-- The mean of a coin with values `1` and `-1`.
private theorem integral_coin [IsProbabilityMeasure μ] {C : Ω → ℝ} (hCm : Measurable C)
    (hC : ∀ ω, C ω = 1 ∨ C ω = -1) : μ[C] = 2 * μ.real {ω | C ω = 1} - 1 := by
  have e : ∀ ω, C ω = 2 * (if C ω = 1 then (1 : ℝ) else 0) - 1 := by
    intro ω
    rcases hC ω with h | h <;> simp [h] <;> norm_num
  have hi : Integrable (fun ω ↦ if C ω = 1 then (1 : ℝ) else 0) μ :=
    integrable_of_abs_le_one ((measurable_const.ite (hCm (measurableSet_singleton 1))
      measurable_const)) fun ω ↦ by split_ifs <;> simp
  rw [integral_congr_ae (ae_of_all _ e), integral_sub (hi.const_mul 2) (integrable_const 1),
    integral_const_mul,
    integral_ite_eq hCm, integral_const, probReal_univ, smul_eq_mul, mul_one]

-- The mean of the forced report.
private theorem integral_forced [IsProbabilityMeasure μ] {D C : Ω → ℝ} (hDm : Measurable D)
    (hCm : Measurable C) (hD : ∀ ω, D ω = 1 ∨ D ω = 0 ∨ D ω = -1)
    (hC : ∀ ω, C ω = 1 ∨ C ω = -1) (hind : IndepFun D C μ) :
    μ[forced D C] = μ.real {ω | D ω = 1} - μ.real {ω | D ω = -1} +
      μ.real {ω | D ω = 0} * (2 * μ.real {ω | C ω = 1} - 1) := by
  set g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0 with hg
  have hgm : Measurable g := measurable_const.ite (measurableSet_singleton 0) measurable_const
  have e : ∀ ω, forced D C ω = D ω + g (D ω) * C ω := by
    intro ω
    by_cases h : D ω = 0
    · simp [forced, hg, h]
    · simp [forced, hg, h]
  have hgC : IndepFun (g ∘ D) C μ := hind.comp hgm measurable_id
  have hDi : Integrable D μ := integrable_of_abs_le_one hDm fun ω ↦ by
    rcases hD ω with h | h | h <;> simp [h]
  have hgCi : Integrable (fun ω ↦ g (D ω) * C ω) μ :=
    integrable_of_abs_le_one ((hgm.comp hDm).mul hCm) fun ω ↦ by
      simp only [hg]; split_ifs <;> rcases hC ω with h | h <;> simp [h]
  have hmul : ∫ ω, g (D ω) * C ω ∂μ = μ[g ∘ D] * μ[C] :=
    hgC.integral_fun_mul_eq_mul_integral (hgm.comp hDm).aestronglyMeasurable
      hCm.aestronglyMeasurable
  rw [integral_congr_ae (ae_of_all _ e), integral_add hDi hgCi, hmul,
    (integral_comparison hDm hD).1, integral_coin hCm hC]
  congr 2
  exact integral_ite_eq hDm 0

omit [MeasurableSpace Ω] in
-- The forced report takes the values `1` and `-1`.
private theorem forced_values {D C : Ω → ℝ} (hD : ∀ ω, D ω = 1 ∨ D ω = 0 ∨ D ω = -1)
    (hC : ∀ ω, C ω = 1 ∨ C ω = -1) (ω : Ω) : forced D C ω = 1 ∨ forced D C ω = -1 := by
  simp only [forced]
  split_ifs with h
  · exact hC ω
  · rcases hD ω with h' | h' | h'
    · exact Or.inl h'
    · exact absurd h' h
    · exact Or.inr h'

-- The forced report is measurable.
private theorem measurable_forced {D C : Ω → ℝ} (hDm : Measurable D) (hCm : Measurable C) :
    Measurable (forced D C) :=
  hCm.ite (hDm (measurableSet_singleton 0)) hDm

-- A value `1` or `-1` has absolute value at most `1`.
private theorem abs_le_one_of_pm {x : ℝ} (h : x = 1 ∨ x = -1) : |x| ≤ 1 := by
  rcases h with h | h <;> simp [h]

-- A comparison has absolute value at most `1`.
private theorem abs_le_one_of_cmp {x : ℝ} (h : x = 1 ∨ x = 0 ∨ x = -1) : |x| ≤ 1 := by
  rcases h with h | h | h <;> simp [h]

/-- **For a comparison with the outcomes $1$, $-1$, $0$ of probabilities $w$, $l$, $t$ and a coin
with values $1$ and $-1$, independent of the outcome, that shows $1$ with probability $b$, the
outcome has mean $d = w - l$ and variance $1 - t - d^2$, and the forced report has mean
$d + t(2b - 1)$ and variance $1 - (d + t(2b - 1))^2$; for $b = 1/2$ the two means agree and the
variance of the forced report is that of the outcome plus $t$.** Let $(\Omega, P)$ be a probability
space and $D$ a measurable random variable with values in $\{1, 0, -1\}$, the outcome of a
comparison of two answers: $1$ when the first answer is better, $-1$ when the second is, $0$ when no
difference is seen; let $w$, $l$ and $t$ be the probabilities of $D = 1$, $D = -1$ and $D = 0$, and
$d = w - l$. Let $C$ be a measurable random variable with values in $\{1, -1\}$, independent of $D$,
with $P(C = 1) = b$, and let $D'$ be $C$ where $D = 0$ and $D$ elsewhere. Then:

1. $w + l + t = 1$;
2. $\mathbb E D = d$;
3. $\operatorname{Var} D = 1 - t - d^2$;
4. $\mathbb E D' = d + t(2b - 1)$;
5. $\operatorname{Var} D' = 1 - (d + t(2b - 1))^2$;
6. if $b = 1/2$, then $\mathbb E D' = \mathbb E D$ and
   $\operatorname{Var} D' = \operatorname{Var} D + t$.

Source: derived here. -/
theorem forced_moments [IsProbabilityMeasure μ] {D C : Ω → ℝ} (hDm : Measurable D)
    (hCm : Measurable C) (hD : ∀ ω, D ω = 1 ∨ D ω = 0 ∨ D ω = -1)
    (hC : ∀ ω, C ω = 1 ∨ C ω = -1) (hind : IndepFun D C μ) {w l t b : ℝ}
    (hw : μ.real {ω | D ω = 1} = w) (hl : μ.real {ω | D ω = -1} = l)
    (ht : μ.real {ω | D ω = 0} = t) (hb : μ.real {ω | C ω = 1} = b) :
    w + l + t = 1 ∧ μ[D] = w - l ∧ Var[D; μ] = 1 - t - (w - l) ^ 2 ∧
      μ[forced D C] = w - l + t * (2 * b - 1) ∧
      Var[forced D C; μ] = 1 - (w - l + t * (2 * b - 1)) ^ 2 ∧
      (b = 1 / 2 → μ[forced D C] = μ[D] ∧ Var[forced D C; μ] = Var[D; μ] + t) := by
  have hsum := sum_levels (μ := μ) hDm hD
  obtain ⟨hmean, hsq⟩ := integral_comparison (μ := μ) hDm hD
  have hF := integral_forced (μ := μ) hDm hCm hD hC hind
  rw [hw, hl, ht] at hsum
  rw [hw, hl] at hmean hsq
  rw [hw, hl, ht, hb] at hF
  -- The variance of the comparison.
  have hvarD : Var[D; μ] = 1 - t - (w - l) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_abs_le_one hDm fun ω ↦ by
      rcases hD ω with h | h | h <;> simp [h]), hsq, hmean]
    linarith
  have hFv := forced_values hD hC
  have hFm := measurable_forced hDm hCm
  have hvarF : Var[forced D C; μ] = 1 - (w - l + t * (2 * b - 1)) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_abs_le_one hFm fun ω ↦ by
      rcases hFv ω with h | h <;> simp [h]), hF]
    have : forced D C ^ 2 = fun _ ↦ (1 : ℝ) := by
      funext ω
      rcases hFv ω with h | h <;> simp [h]
    rw [this, integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨by linarith, hmean, hvarD, hF, hvarF, fun hb2 ↦ ⟨?_, ?_⟩⟩
  · rw [hF, hmean, hb2]; ring
  · rw [hvarF, hvarD, hb2]; ring

/-- **For $n \ge 1$ comparisons with the outcomes $1$, $-1$, $0$ of probabilities $w$, $l$, $t$,
independent outcomes, fair coins each independent of its outcome and independent forced reports, the
average of the outcomes has variance $(1 - t - d^2)/n$ and the average of the forced reports
$(1 - d^2)/n$, with $d = w - l$.** Let $(\Omega, P)$ be a probability space and $n \ge 1$. For
$i = 1, \dots, n$ let $D_i$ be a measurable random variable with values in $\{1, 0, -1\}$ with
$P(D_i = 1) = w$, $P(D_i = -1) = l$ and $P(D_i = 0) = t$, and $C_i$ a measurable random variable
with values in $\{1, -1\}$, independent of $D_i$, with $P(C_i = 1) = 1/2$; let $D'_i$ be $C_i$ where
$D_i = 0$ and $D_i$ elsewhere, and $d = w - l$. Assume that $D_1, \dots, D_n$ are independent and
that $D'_1, \dots, D'_n$ are independent; both hold when the pairs $(D_i, C_i)$ are independent.
Then:

1. $\operatorname{Var}\bigl(\frac1n \sum_i D_i\bigr) = (1 - t - d^2)/n$;
2. $\operatorname{Var}\bigl(\frac1n \sum_i D'_i\bigr) = (1 - d^2)/n$.

The usual reading is $n$ comparisons of the same two answers.

Source: derived here. -/
theorem variance_average_forced [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {D C : Fin n → Ω → ℝ} (hDm : ∀ i, Measurable (D i)) (hCm : ∀ i, Measurable (C i))
    (hD : ∀ i ω, D i ω = 1 ∨ D i ω = 0 ∨ D i ω = -1) (hC : ∀ i ω, C i ω = 1 ∨ C i ω = -1)
    (hind : ∀ i, IndepFun (D i) (C i) μ) (hDind : iIndepFun D μ)
    (hFind : iIndepFun (fun i ↦ forced (D i) (C i)) μ) {w l t : ℝ}
    (hw : ∀ i, μ.real {ω | D i ω = 1} = w) (hl : ∀ i, μ.real {ω | D i ω = -1} = l)
    (ht : ∀ i, μ.real {ω | D i ω = 0} = t) (hb : ∀ i, μ.real {ω | C i ω = 1} = 1 / 2) :
    Var[fun ω ↦ (∑ i, D i ω) / n; μ] = (1 - t - (w - l) ^ 2) / n ∧
      Var[fun ω ↦ (∑ i, forced (D i) (C i) ω) / n; μ] = (1 - (w - l) ^ 2) / n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm := fun i ↦ forced_moments (μ := μ) (hDm i) (hCm i) (hD i) (hC i) (hind i) (hw i)
    (hl i) (ht i) (hb i)
  have h1 := MathlibExt.Probability.variance_sample_mean (μ := μ) (X := D)
    (fun i ↦ memLp_two_of_abs_le_one (hDm i) fun ω ↦ abs_le_one_of_cmp (hD i ω)) hDind
    (fun i ↦ (hm i).2.2.1)
  have h2 := MathlibExt.Probability.variance_sample_mean (μ := μ)
    (X := fun i ↦ forced (D i) (C i)) (sigma2 := 1 - (w - l) ^ 2)
    (fun i ↦ memLp_two_of_abs_le_one (measurable_forced (hDm i) (hCm i)) fun ω ↦
      abs_le_one_of_pm (forced_values (hD i) (hC i) ω)) hFind
    (fun i ↦ by rw [(hm i).2.2.2.2.1]; ring)
  simp only [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- **For real numbers $t \ge 0$ and $d$ with $d^2 + t < 1$ and integers $m, n \ge 1$, the variance
$(1 - d^2)/m$ of $m$ forced comparisons is at most the variance $(1 - t - d^2)/n$ of $n$ unforced
ones exactly when $m \ge n(1 - d^2)/(1 - t - d^2)$, and this factor is at least $1/(1 - t)$, with
equality exactly when $d = 0$ or $t = 0$.** Let $t \ge 0$ and $d$ be real numbers with
$d^2 + t < 1$, and $m, n \ge 1$ integers. Then:

1. $(1 - d^2)/m \le (1 - t - d^2)/n$ exactly when $n (1 - d^2)/(1 - t - d^2) \le m$;
2. $1/(1 - t) \le (1 - d^2)/(1 - t - d^2)$;
3. equality holds in item 2 exactly when $d = 0$ or $t = 0$.

Source: derived here. -/
theorem forced_comparisons {d t : ℝ} (ht : 0 ≤ t) (hdt : d ^ 2 + t < 1) {m n : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    ((1 - d ^ 2) / m ≤ (1 - t - d ^ 2) / n ↔ n * ((1 - d ^ 2) / (1 - t - d ^ 2)) ≤ m) ∧
      1 / (1 - t) ≤ (1 - d ^ 2) / (1 - t - d ^ 2) ∧
      (1 / (1 - t) = (1 - d ^ 2) / (1 - t - d ^ 2) ↔ d = 0 ∨ t = 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hA : 0 < 1 - t - d ^ 2 := by linarith
  have hB : 0 < 1 - t := by nlinarith [sq_nonneg d]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hm' hn', ← mul_div_assoc, div_le_iff₀ hA]
    constructor <;> intro h <;> linarith
  · rw [div_le_div_iff₀ hB hA]
    nlinarith [mul_nonneg ht (sq_nonneg d)]
  · rw [div_eq_div_iff hB.ne' hA.ne']
    constructor
    · intro h
      have h0 : t * d ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact Or.inr h'
      · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h')
    · rintro (h | h) <;> subst h <;> ring

/-- **For a comparison with the outcomes $1$, $-1$, $0$ of probabilities $w$, $l$, $t$ and coins
with values $1$ and $-1$, each independent of the outcome and showing $1$ with probability $b$, the
mean of the forced report has the sign opposite to $d = w - l$ exactly when $t(2b - 1)$ has the sign
opposite to $d$ and a larger absolute value, it is $0$ when they have opposite signs and equal
absolute values, and the mean of the report in one order and the opposite of the report in the other
order is $d$.** Let $(\Omega, P)$ be a probability space and $D$ a measurable random variable with
values in $\{1, 0, -1\}$, the outcome of a comparison of two answers: $1$ when the first answer is
better, $-1$ when the second is, $0$ when no difference is seen; let $w$, $l$ and $t$ be the
probabilities of $D = 1$, $D = -1$ and $D = 0$, and $d = w - l$. Let $C$ and $C'$ be measurable
random variables with values in $\{1, -1\}$, each independent of $D$, with
$P(C = 1) = P(C' = 1) = b$; they need not be independent of each other. In the first order the
forced report is $D'$, equal to $C$ where $D = 0$ and to $D$ elsewhere. In the other order the
outcome is taken to be $-D$: the judge sees the same difference with the places exchanged, and keeps
the habit $b$ of naming the first place. The forced report is then $D''$, equal to $C'$ where
$D = 0$ and to $-D$ elsewhere. Let $e = t(2b - 1)$. Then:

1. $d \, \mathbb E D' < 0$ exactly when $d e < 0$ and $|d| < |e|$;
2. if $d e < 0$ and $|d| = |e|$, then $\mathbb E D' = 0$;
3. $\mathbb E \bigl[(D' - D'')/2\bigr] = d$.

Source: derived here. -/
theorem mean_forced_both_orders [IsProbabilityMeasure μ] {D C C' : Ω → ℝ} (hDm : Measurable D)
    (hCm : Measurable C) (hC'm : Measurable C') (hD : ∀ ω, D ω = 1 ∨ D ω = 0 ∨ D ω = -1)
    (hC : ∀ ω, C ω = 1 ∨ C ω = -1) (hC' : ∀ ω, C' ω = 1 ∨ C' ω = -1)
    (hind : IndepFun D C μ) (hind' : IndepFun D C' μ) {w l t b : ℝ}
    (hw : μ.real {ω | D ω = 1} = w) (hl : μ.real {ω | D ω = -1} = l)
    (ht : μ.real {ω | D ω = 0} = t) (hb : μ.real {ω | C ω = 1} = b)
    (hb' : μ.real {ω | C' ω = 1} = b) :
    ((w - l) * μ[forced D C] < 0 ↔
        (w - l) * (t * (2 * b - 1)) < 0 ∧ |w - l| < |t * (2 * b - 1)|) ∧
      ((w - l) * (t * (2 * b - 1)) < 0 → |w - l| = |t * (2 * b - 1)| → μ[forced D C] = 0) ∧
      μ[fun ω ↦ (forced D C ω - forced (fun ω ↦ -D ω) C' ω) / 2] = w - l := by
  have hF := integral_forced (μ := μ) hDm hCm hD hC hind
  rw [hw, hl, ht, hb] at hF
  have hnD : ∀ ω, -D ω = 1 ∨ -D ω = 0 ∨ -D ω = -1 := fun ω ↦ by
    rcases hD ω with h | h | h <;> simp [h]
  have hF' := integral_forced (μ := μ) (D := fun ω ↦ -D ω) hDm.neg hC'm hnD hC'
    (hind'.comp measurable_neg measurable_id)
  have s1 : {ω | -D ω = 1} = {ω | D ω = -1} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have s2 : {ω | -D ω = -1} = {ω | D ω = 1} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have s3 : {ω | -D ω = 0} = {ω | D ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, neg_eq_zero]
  simp only [s1, s2, s3, hw, hl, ht, hb'] at hF'
  refine ⟨?_, fun hneg habs ↦ ?_, ?_⟩
  · rw [hF]
    set d := w - l
    set e := t * (2 * b - 1)
    rcases lt_trichotomy d 0 with hd | hd | hd
    · rw [abs_of_neg hd]
      constructor
      · intro h
        have h1 : 0 < d + e := by nlinarith
        have h2 : 0 < e := by linarith
        exact ⟨by nlinarith, by rw [abs_of_pos h2]; linarith⟩
      · rintro ⟨h1, h2⟩
        have he : 0 < e := by nlinarith
        rw [abs_of_pos he] at h2
        nlinarith
    · simp [hd]
    · rw [abs_of_pos hd]
      constructor
      · intro h
        have h1 : d + e < 0 := by nlinarith
        have h2 : e < 0 := by linarith
        exact ⟨by nlinarith, by rw [abs_of_neg h2]; linarith⟩
      · rintro ⟨h1, h2⟩
        have he : e < 0 := by nlinarith
        rw [abs_of_neg he] at h2
        nlinarith
  · -- At equal size and opposite signs the two terms cancel.
    rw [hF]
    rcases lt_trichotomy (w - l) 0 with hd | hd | hd
    · have he : 0 < t * (2 * b - 1) := by nlinarith
      rw [abs_of_neg hd, abs_of_pos he] at habs
      linarith
    · rw [hd, zero_mul] at hneg
      exact absurd hneg (lt_irrefl 0)
    · have he : t * (2 * b - 1) < 0 := by nlinarith
      rw [abs_of_pos hd, abs_of_neg he] at habs
      linarith
  · have hi : Integrable (forced D C) μ :=
      integrable_of_abs_le_one (measurable_forced hDm hCm) fun ω ↦
        abs_le_one_of_pm (forced_values hD hC ω)
    have hi' : Integrable (forced (fun ω ↦ -D ω) C') μ :=
      integrable_of_abs_le_one (measurable_forced hDm.neg hC'm) fun ω ↦
        abs_le_one_of_pm (forced_values hnD hC' ω)
    rw [integral_div, integral_sub hi hi', hF, hF']
    ring

/-- **For real numbers $w$, $l$, $t$ with $w + l + t = 1$ and $t < 1$, the share $w/(w + l)$ exceeds
$1/2$ by $d/(2(1 - t))$, where $d = w - l$, it exceeds $1/2$ exactly when $d > 0$, and $w + t/2$
exceeds $1/2$ by $d/2$.** Let $w$, $l$, $t$ be real numbers with $w + l + t = 1$ and $t < 1$, and
$d = w - l$. Then:

1. $w/(w + l) - 1/2 = d/(2(1 - t))$;
2. $1/2 < w/(w + l)$ exactly when $0 < d$;
3. $w + t/2 - 1/2 = d/2$.

When $w$, $l$, $t$ are the probabilities of a win, a loss and no difference, $w/(w + l)$ is the
probability of a win given that the comparison is decided, and $w + t/2$ is the half-win rate, which
counts no difference as half a win; for $t = 1$ no comparison is decided.

Source: derived here. -/
theorem share_of_decided {w l t : ℝ} (hsum : w + l + t = 1) (ht : t < 1) :
    w / (w + l) - 1 / 2 = (w - l) / (2 * (1 - t)) ∧ (1 / 2 < w / (w + l) ↔ 0 < w - l) ∧
      w + t / 2 - 1 / 2 = (w - l) / 2 := by
  have hwl : w + l = 1 - t := by linarith
  have h1t : 0 < 1 - t := by linarith
  refine ⟨?_, ?_, by linarith⟩
  · rw [hwl]
    field_simp
    linarith
  · rw [hwl, lt_div_iff₀ h1t]
    constructor <;> intro h <;> linarith

end MathlibExt.Probability.Statistics.ForcedChoice
