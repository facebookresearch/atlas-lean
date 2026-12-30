/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The win rate and the mean score can name different models

Two models are compared on the same questions in two ways: by the win rate, the share of questions
on which the first model scores higher with a tie counted as half a win, and by the difference of
the mean scores. When do the two reports agree, and how far apart can they be?

Let $X$ and $Y$ be measurable real scores of the two models on the same space with a measure $P$.
Write $D = X - Y$, $w = P(X > Y)$ and $l = P(X < Y)$, and $E[D]$ for the integral of $D$ when it is
integrable. For a probability measure $w$ and $l$ are the probabilities that the first model wins
and that it loses on a random question, and $E[D]$ is the expected score difference; it equals
$E[X] - E[Y]$ when both scores are integrable. The first four theorems allow arbitrary finite
measures. The laws prescribed in the fifth force $P$ to be a probability measure, and in the sixth
the pairwise independence forces a nonzero finite measure to have total mass one.

* `winRate`: the win rate $(1 + w - l)/2$ of the first model, which is $w + P(X = Y)/2$ for a
  probability measure.
* `right_or_wrong`: if $X$ and $Y$ are $0$ or $1$ almost everywhere, then $w - l = E[X] - E[Y]$ and
  the win rate is $(1 + E[X] - E[Y])/2$, so the two reports order the two models in the same way.
* `graded_scores`: if $X$ and $Y$ lie in $[0, 1]$ almost everywhere, then $-l \le E[D] \le w$, with
  $-l < E[D]$ when $w > 0$ and $E[D] < w$ when $l > 0$; when $w + l \le 1$, every number strictly
  between $-l$ and $w$ is the mean difference of scores in $[0, 1]$ under a probability measure on
  three points with the same $w$ and $l$.
* `comparable_sizes`: if $a \le |D| \le b$ almost everywhere on $\{D \ne 0\}$, then
  $a w - b l \le E[D] \le b w - a l$, with equality on the left when $D$ is $a$ on $\{D > 0\}$ and
  $-b$ on $\{D < 0\}$ and on the right when it is $b$ and $-a$ there; so $b l \le a w$ implies
  $E[D] \ge 0$.
* `symmetric_differences`: if $D - d$ and $d - D$ have the same image measure for some $d \ge 0$,
  then $w - l = P(0 < D \le 2d) \ge 0$, and $E[D] = d \, P(\Omega)$ when $D$ is integrable; for
  $d > 0$, $w = l$ exactly when $P(0 \le D \le 2d) = 0$.
* `nontransitive_scores`: three pairwise independent scores, uniform on $\{2/9, 4/9, 1\}$,
  $\{1/9, 6/9, 8/9\}$ and $\{3/9, 5/9, 7/9\}$, all have the mean $5/9$, each beats the next in the
  cycle with probability $5/9$, and no three numbers order them as these probabilities above $1/2$
  do.
* `more_questions`: if the differences $X_k - Y_k$ on the questions $k = 0, 1, \dots$ are pairwise
  independent and identically distributed and $X_0 - Y_0$ is integrable, then almost everywhere the
  share of wins minus the share of losses among the first $n$ questions tends to $w - l$ and the
  average difference to $E[X_0 - Y_0]$, with $w$ and $l$ those of question $0$; if $w > l$ and
  $E[X_0 - Y_0] < 0$, then for all large $n$ the first model wins more of the first $n$ questions
  than it loses and has the smaller total score.

**Reading.** If the objective is to maximize the expected score, the sign of the expected score
difference says which model is preferable. Under a probability law, the win rate is the probability
that a person who sees both answers and chooses the one with the higher score chooses the first
model, with ties split fairly. For right-or-wrong answers the two comparisons agree. For graded
scores they can disagree: with $w = 9/10$ and $l = 1/10$ the expected difference can be any number
in $(-1/10, 9/10)$, negative ones included. With whole grades from $1$ to $10$, at least nine wins
for each loss guarantee an expected difference of at least $0$. Under the assumptions of the last
theorem more questions do not settle a strict disagreement: if the two population reports strictly
favor opposite models, then almost surely, for all sufficiently large numbers of questions, the two
empirical reports favor those opposite models. Not claimed: that either report is universally
preferable, scores that are incomparable across models, confidence intervals.

## References

* N. Etemadi, *An Elementary Proof of the Strong Law of Large Numbers*, Zeitschrift für
  Wahrscheinlichkeitstheorie und verwandte Gebiete 55 (1981), 119–122, Theorem 1 (not read;
  unverified).
* F. Wilcoxon, *Individual comparisons by ranking methods*, Biometrics Bull. 1 (1945), 80–83 (not
  read; unverified).
* C. Geyer, *Nonparametric Tests and Confidence Intervals*, §§1.1–1.2,
  <https://www.stat.umn.edu/geyer/old03/5102/notes/rank.pdf> (not read; unverified).
* Penn State STAT 500, Lesson 11, *The Sign Test*, <https://online.stat.psu.edu/stat500/Lesson11>
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace MathlibExt.Probability.Statistics.WinRateAndMeanScore

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

-- The difference splits into its parts on wins and on losses.
private lemma diff_split (X Y : Ω → ℝ) (ω : Ω) :
    X ω - Y ω = {ω | Y ω < X ω}.indicator (fun ω ↦ X ω - Y ω) ω +
      {ω | X ω < Y ω}.indicator (fun ω ↦ X ω - Y ω) ω := by
  by_cases h1 : Y ω < X ω
  · have h2 : ¬ X ω < Y ω := not_lt.2 h1.le
    simp [h1, h2]
  · by_cases h2 : X ω < Y ω
    · simp [h1, h2]
    · have h3 : X ω = Y ω := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      simp [h3]

-- The mean difference is the sum of its parts on wins and on losses.
private lemma integral_diff_split {P : Measure Ω} {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hD : Integrable (fun ω ↦ X ω - Y ω) P) :
    ∫ ω, X ω - Y ω ∂P = ∫ ω, {ω | Y ω < X ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P +
      ∫ ω, {ω | X ω < Y ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P := by
  rw [← integral_add (hD.indicator (measurableSet_lt hY hX))
    (hD.indicator (measurableSet_lt hX hY))]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ diff_split X Y ω)

-- Upper bound for the integral of a function on a set where it is at most `c`.
private lemma integral_indicator_le {P : Measure Ω} [IsFiniteMeasure P] {S : Set Ω}
    (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Integrable f P) {c : ℝ}
    (h : ∀ᵐ ω ∂P, ω ∈ S → f ω ≤ c) : ∫ ω, S.indicator f ω ∂P ≤ c * P.real S := by
  have h1 : ∫ ω, S.indicator (fun _ ↦ c) ω ∂P = c * P.real S := by
    rw [integral_indicator_const c hS, smul_eq_mul, mul_comm]
  rw [← h1]
  refine integral_mono_ae (hf.indicator hS) ((integrable_const c).indicator hS) ?_
  filter_upwards [h] with ω hω
  by_cases hm : ω ∈ S
  · simp only [Set.indicator_of_mem hm]
    exact hω hm
  · simp only [Set.indicator_of_notMem hm, le_refl]

-- Lower bound for the integral of a function on a set where it is at least `c`.
private lemma le_integral_indicator {P : Measure Ω} [IsFiniteMeasure P] {S : Set Ω}
    (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Integrable f P) {c : ℝ}
    (h : ∀ᵐ ω ∂P, ω ∈ S → c ≤ f ω) : c * P.real S ≤ ∫ ω, S.indicator f ω ∂P := by
  have h1 : ∫ ω, S.indicator (fun _ ↦ c) ω ∂P = c * P.real S := by
    rw [integral_indicator_const c hS, smul_eq_mul, mul_comm]
  rw [← h1]
  refine integral_mono_ae ((integrable_const c).indicator hS) (hf.indicator hS) ?_
  filter_upwards [h] with ω hω
  by_cases hm : ω ∈ S
  · simp only [Set.indicator_of_mem hm]
    exact hω hm
  · simp only [Set.indicator_of_notMem hm, le_refl]

-- The integral of a function on a set where it equals `c`.
private lemma integral_indicator_eq {P : Measure Ω} {S : Set Ω} (hS : MeasurableSet S)
    {f : Ω → ℝ} {c : ℝ} (h : ∀ᵐ ω ∂P, ω ∈ S → f ω = c) :
    ∫ ω, S.indicator f ω ∂P = c * P.real S := by
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const c hS]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  by_cases hm : ω ∈ S
  · simp only [Set.indicator_of_mem hm]
    exact hω hm
  · simp only [Set.indicator_of_notMem hm]

-- A function positive on a set of positive mass has a positive integral on this set.
private lemma integral_indicator_pos {P : Measure Ω} {S : Set Ω}
    (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Integrable f P) (hpos : ∀ ω ∈ S, 0 < f ω)
    (hS0 : 0 < P.real S) : 0 < ∫ ω, S.indicator f ω ∂P := by
  have hnn : 0 ≤ᵐ[P] S.indicator f := Eventually.of_forall fun ω ↦ by
    by_cases hm : ω ∈ S
    · simp only [Set.indicator_of_mem hm, Pi.zero_apply]
      exact (hpos ω hm).le
    · simp only [Set.indicator_of_notMem hm, Pi.zero_apply, le_refl]
  rw [integral_pos_iff_support_of_nonneg_ae hnn (hf.indicator hS)]
  have hsupp : S ⊆ Function.support (S.indicator f) := fun ω hm ↦ by
    simp only [Function.mem_support, Set.indicator_of_mem hm]
    exact (hpos ω hm).ne'
  have hne : P S ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hS0
  exact (pos_iff_ne_zero.2 hne).trans_le (measure_mono hsupp)

/-- **Win rate with half credit for ties.** For a measure $P$ and real functions $X$ and $Y$, the
win rate of $X$ against $Y$ is $\bigl(1 + P(X > Y) - P(X < Y)\bigr)/2$. For measurable $X$ and $Y$
under a probability measure this equals $P(X > Y) + P(X = Y)/2$. For a finite measure that is not a
probability measure it is only this number, which need not lie in $[0, 1]$; an event of infinite
mass counts as $0$, without a probability interpretation.

Source: introduced here, with the half credit for ties of the Mann–Whitney statistic. -/
noncomputable def winRate (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  (1 + P.real {ω | Y ω < X ω} - P.real {ω | X ω < Y ω}) / 2

/-- **If two measurable scores are $0$ or $1$ almost everywhere under a finite measure $P$, then
$P(X > Y) - P(X < Y) = \int X \, dP - \int Y \, dP$.** Let $P$ be a finite measure and $X$, $Y$
measurable real functions that are $0$ or $1$ almost everywhere. Then
$P(X > Y) - P(X < Y) = \int X \, dP - \int Y \, dP$ and the win rate of $X$ against $Y$ is
$(1 + \int X \, dP - \int Y \, dP)/2$. For a probability measure, the probability of a win minus the
probability of a loss is the difference of the mean scores.

Source: derived here.
-/
theorem right_or_wrong {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hX01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) (hY01 : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) :
    P.real {ω | Y ω < X ω} - P.real {ω | X ω < Y ω} = ∫ ω, X ω ∂P - ∫ ω, Y ω ∂P ∧
      winRate P X Y = (1 + ∫ ω, X ω ∂P - ∫ ω, Y ω ∂P) / 2 := by
  have hW := measurableSet_lt hY hX
  have hL := measurableSet_lt hX hY
  have hXi : Integrable X P := Integrable.of_bound hX.aestronglyMeasurable 1 (by
    filter_upwards [hX01] with ω h
    rcases h with h | h <;> simp [h])
  have hYi : Integrable Y P := Integrable.of_bound hY.aestronglyMeasurable 1 (by
    filter_upwards [hY01] with ω h
    rcases h with h | h <;> simp [h])
  have hae : (fun ω ↦ X ω - Y ω) =ᵐ[P] fun ω ↦
      {ω | Y ω < X ω}.indicator (fun _ ↦ (1 : ℝ)) ω -
        {ω | X ω < Y ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hX01, hY01] with ω hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [hx, hy]
  have key : ∫ ω, X ω ∂P - ∫ ω, Y ω ∂P =
      P.real {ω | Y ω < X ω} - P.real {ω | X ω < Y ω} := by
    rw [← integral_sub hXi hYi, integral_congr_ae hae,
      integral_sub ((integrable_const (1 : ℝ)).indicator hW)
        ((integrable_const (1 : ℝ)).indicator hL),
      integral_indicator_const _ hW, integral_indicator_const _ hL]
    simp
  refine ⟨key.symm, ?_⟩
  rw [winRate]
  linarith

/-- **If two measurable scores lie in $[0, 1]$ almost everywhere under a finite measure $P$, then
$-l \le \int (X - Y) \, dP \le w$ for $w = P(X > Y)$ and $l = P(X < Y)$, strictly on the left if
$w > 0$ and on the right if $l > 0$, and if $w + l \le 1$, every number strictly between $-l$ and
$w$ is the mean difference of scores in $[0, 1]$ under a probability measure on three points with
the same $w$ and $l$.** Let $P$ be a finite measure and $X$, $Y$ measurable real functions with
values in $[0, 1]$ almost everywhere; write $w = P(X > Y)$ and $l = P(X < Y)$. Then
$-l \le \int (X - Y) \, dP \le w$; if $w > 0$ then $-l < \int (X - Y) \, dP$; if $l > 0$ then
$\int (X - Y) \, dP < w$. If moreover $w + l \le 1$, which holds for a probability measure, then for
every real $m$ with $-l < m < w$ there are a probability measure $Q$ on three points and functions
$X'$, $Y'$ on them with values in $[0, 1]$ such that $Q(X' > Y') = w$, $Q(X' < Y') = l$ and
$\int (X' - Y') \, dQ = m$.

Source: derived here.
-/
theorem graded_scores {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hX01 : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    -P.real {ω | X ω < Y ω} ≤ ∫ ω, X ω - Y ω ∂P ∧
      ∫ ω, X ω - Y ω ∂P ≤ P.real {ω | Y ω < X ω} ∧
      (0 < P.real {ω | Y ω < X ω} → -P.real {ω | X ω < Y ω} < ∫ ω, X ω - Y ω ∂P) ∧
      (0 < P.real {ω | X ω < Y ω} → ∫ ω, X ω - Y ω ∂P < P.real {ω | Y ω < X ω}) ∧
      (P.real {ω | Y ω < X ω} + P.real {ω | X ω < Y ω} ≤ 1 → ∀ m : ℝ,
        -P.real {ω | X ω < Y ω} < m → m < P.real {ω | Y ω < X ω} →
        ∃ (Q : Measure (Fin 3)) (_ : IsProbabilityMeasure Q) (X' Y' : Fin 3 → ℝ),
          (∀ q, X' q ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, Y' q ∈ Set.Icc (0 : ℝ) 1) ∧
          Q.real {q | Y' q < X' q} = P.real {ω | Y ω < X ω} ∧
          Q.real {q | X' q < Y' q} = P.real {ω | X ω < Y ω} ∧
          ∫ q, X' q - Y' q ∂Q = m) := by
  have hW := measurableSet_lt hY hX
  have hL := measurableSet_lt hX hY
  have hb : ∀ᵐ ω ∂P, X ω - Y ω ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hX01, hY01] with ω hx hy
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hD : Integrable (fun ω ↦ X ω - Y ω) P :=
    Integrable.of_bound (hX.sub hY).aestronglyMeasurable 1 (by
      filter_upwards [hb] with ω h
      rw [Real.norm_eq_abs]
      exact abs_le.2 h)
  have hsplit := integral_diff_split hX hY hD
  have hW1 : ∫ ω, {ω | Y ω < X ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P ≤
      1 * P.real {ω | Y ω < X ω} := integral_indicator_le hW hD (by
    filter_upwards [hb] with ω h _
    exact h.2)
  have hL1 : -1 * P.real {ω | X ω < Y ω} ≤
      ∫ ω, {ω | X ω < Y ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P :=
    le_integral_indicator hL hD (by
      filter_upwards [hb] with ω h _
      exact h.1)
  have hWnn : 0 * P.real {ω | Y ω < X ω} ≤
      ∫ ω, {ω | Y ω < X ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P :=
    le_integral_indicator hW hD (Eventually.of_forall fun ω hm ↦ by
      have hm' : Y ω < X ω := hm
      linarith)
  have hLnp : ∫ ω, {ω | X ω < Y ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P ≤
      0 * P.real {ω | X ω < Y ω} := integral_indicator_le hL hD
    (Eventually.of_forall fun ω hm ↦ by
      have hm' : X ω < Y ω := hm
      linarith)
  refine ⟨by linarith, by linarith, fun hw ↦ ?_, fun hl ↦ ?_, fun hsum m hm1 hm2 ↦ ?_⟩
  · have := integral_indicator_pos hW hD (fun ω hm ↦ by
      have hm' : Y ω < X ω := hm
      linarith) hw
    linarith
  · have hneg := integral_indicator_pos hL hD.neg (fun ω hm ↦ by
      have hm' : X ω < Y ω := hm
      simp only [Pi.neg_apply]
      linarith) hl
    have heq : ∫ ω, {ω | X ω < Y ω}.indicator (-fun ω ↦ X ω - Y ω) ω ∂P =
        -∫ ω, {ω | X ω < Y ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        by_cases hm : X ω < Y ω
        · simp [hm]
        · simp [hm])
    linarith
  · set w := P.real {ω | Y ω < X ω} with hw
    set l := P.real {ω | X ω < Y ω} with hl
    have hw0 : 0 ≤ w := measureReal_nonneg
    have hl0 : 0 ≤ l := measureReal_nonneg
    have hwl : 0 < w + l := by linarith
    set α := (m + l) / (w + l) with hα
    set β := (w - m) / (w + l) with hβ
    have hα0 : 0 < α := div_pos (by linarith) hwl
    have hα1 : α < 1 := (div_lt_one hwl).2 (by linarith)
    have hβ0 : 0 < β := div_pos (by linarith) hwl
    have hβ1 : β < 1 := (div_lt_one hwl).2 (by linarith)
    let p : Fin 3 → ℝ≥0∞ :=
      ![ENNReal.ofReal w, ENNReal.ofReal l, ENNReal.ofReal (1 - w - l)]
    have hp : ∑ i, p i = 1 := by
      simp only [p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← ENNReal.ofReal_add hw0 hl0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf
      exact ENNReal.ofReal_one
    let Q : Measure (Fin 3) := (PMF.ofFintype p hp).toMeasure
    have hQ : ∀ i, Q.real {i} = (p i).toReal := fun i ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
        PMF.ofFintype_apply]
    have hp0 : (p 0).toReal = w := ENNReal.toReal_ofReal hw0
    have hp1 : (p 1).toReal = l := ENNReal.toReal_ofReal hl0
    have hp2 : (p 2).toReal = 1 - w - l := ENNReal.toReal_ofReal (by linarith)
    let X' : Fin 3 → ℝ := ![α, 0, 0]
    let Y' : Fin 3 → ℝ := ![0, β, 0]
    have hwin : {i | Y' i < X' i} = {0} := by
      ext i
      fin_cases i <;> simp [X', Y', hα0, hβ0.le]
    have hloss : {i | X' i < Y' i} = {1} := by
      ext i
      fin_cases i <;> simp [X', Y', hα0.le, hβ0]
    refine ⟨Q, inferInstance, X', Y', fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp [X', hα0.le, hα1.le]
    · fin_cases i <;> simp [Y', hβ0.le, hβ1.le]
    · rw [hwin, hQ, hp0]
    · rw [hloss, hQ, hp1]
    · rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three, hQ, hQ, hQ, hp0, hp1, hp2]
      simp only [X', Y', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, smul_eq_mul]
      rw [hα, hβ]
      field_simp
      ring

/-- **If two measurable scores satisfy $a \le |X - Y| \le b$ almost everywhere on $\{X \ne Y\}$
under a finite measure $P$, then $a w - b l \le \int (X - Y) \, dP \le b w - a l$ for $w = P(X > Y)$
and $l = P(X < Y)$, the lower bound is attained when $X - Y$ is $a$ on $\{X > Y\}$ and $-b$ on
$\{X < Y\}$, the upper one when it is $b$ and $-a$ there, and $b l \le a w$ implies
$\int (X - Y) \, dP \ge 0$.** Let $P$ be a finite measure, $X$, $Y$ measurable real functions and
$a$, $b$ real numbers with $a \le |X - Y| \le b$ almost everywhere on $\{X \ne Y\}$; write
$w = P(X > Y)$ and $l = P(X < Y)$. Then $a w - b l \le \int (X - Y) \, dP \le b w - a l$; if
$b l \le a w$ then $\int (X - Y) \, dP \ge 0$. If $X - Y = a$ almost everywhere on $\{X > Y\}$ and
$Y - X = b$ almost everywhere on $\{X < Y\}$, then $\int (X - Y) \, dP = a w - b l$; if $X - Y = b$
almost everywhere on $\{X > Y\}$ and $Y - X = a$ almost everywhere on $\{X < Y\}$, then
$\int (X - Y) \, dP = b w - a l$.

Source: derived here.
-/
theorem comparable_sizes {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {a b : ℝ}
    (hab : ∀ᵐ ω ∂P, X ω ≠ Y ω → a ≤ |X ω - Y ω| ∧ |X ω - Y ω| ≤ b) :
    a * P.real {ω | Y ω < X ω} - b * P.real {ω | X ω < Y ω} ≤ ∫ ω, X ω - Y ω ∂P ∧
      ∫ ω, X ω - Y ω ∂P ≤ b * P.real {ω | Y ω < X ω} - a * P.real {ω | X ω < Y ω} ∧
      (b * P.real {ω | X ω < Y ω} ≤ a * P.real {ω | Y ω < X ω} →
        0 ≤ ∫ ω, X ω - Y ω ∂P) ∧
      ((∀ᵐ ω ∂P, Y ω < X ω → X ω - Y ω = a) → (∀ᵐ ω ∂P, X ω < Y ω → Y ω - X ω = b) →
        ∫ ω, X ω - Y ω ∂P = a * P.real {ω | Y ω < X ω} - b * P.real {ω | X ω < Y ω}) ∧
      ((∀ᵐ ω ∂P, Y ω < X ω → X ω - Y ω = b) → (∀ᵐ ω ∂P, X ω < Y ω → Y ω - X ω = a) →
        ∫ ω, X ω - Y ω ∂P = b * P.real {ω | Y ω < X ω} - a * P.real {ω | X ω < Y ω}) := by
  have hW := measurableSet_lt hY hX
  have hL := measurableSet_lt hX hY
  have hD : Integrable (fun ω ↦ X ω - Y ω) P :=
    Integrable.of_bound (hX.sub hY).aestronglyMeasurable (max b 0) (by
      filter_upwards [hab] with ω h
      by_cases hxy : X ω = Y ω
      · simp [hxy]
      · rw [Real.norm_eq_abs]
        exact (h hxy).2.trans (le_max_left _ _))
  have hsplit := integral_diff_split hX hY hD
  have hW1 : ∫ ω, {ω | Y ω < X ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P ≤
      b * P.real {ω | Y ω < X ω} := integral_indicator_le hW hD (by
    filter_upwards [hab] with ω h hm
    have h' := (h (ne_of_gt hm)).2
    rwa [abs_of_pos (by simpa using hm)] at h')
  have hW0 : a * P.real {ω | Y ω < X ω} ≤
      ∫ ω, {ω | Y ω < X ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P :=
    le_integral_indicator hW hD (by
      filter_upwards [hab] with ω h hm
      have h' := (h (ne_of_gt hm)).1
      rwa [abs_of_pos (by simpa using hm)] at h')
  have hL1 : ∫ ω, {ω | X ω < Y ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P ≤
      -a * P.real {ω | X ω < Y ω} := integral_indicator_le hL hD (by
    filter_upwards [hab] with ω h hm
    have h' := (h (ne_of_lt hm)).1
    rw [abs_of_neg (by simpa using hm)] at h'
    linarith)
  have hL0 : -b * P.real {ω | X ω < Y ω} ≤
      ∫ ω, {ω | X ω < Y ω}.indicator (fun ω ↦ X ω - Y ω) ω ∂P :=
    le_integral_indicator hL hD (by
      filter_upwards [hab] with ω h hm
      have h' := (h (ne_of_lt hm)).2
      rw [abs_of_neg (by simpa using hm)] at h'
      linarith)
  refine ⟨by linarith, by linarith, fun h ↦ by linarith, fun ha hb ↦ ?_, fun hb ha ↦ ?_⟩
  · rw [hsplit, integral_indicator_eq hW (c := a) (by
        filter_upwards [ha] with ω h hm
        exact h hm),
      integral_indicator_eq hL (c := -b) (by
        filter_upwards [hb] with ω h hm
        linarith [h hm])]
    ring
  · rw [hsplit, integral_indicator_eq hW (c := b) (by
        filter_upwards [hb] with ω h hm
        exact h hm),
      integral_indicator_eq hL (c := -a) (by
        filter_upwards [ha] with ω h hm
        linarith [h hm])]
    ring

/-- **If $X - Y - d$ and $d - (X - Y)$ have the same image measure under a finite measure $P$ for
measurable scores $X$, $Y$ and some $d \ge 0$, then
$P(X > Y) - P(X < Y) = P(0 < X - Y \le 2d) \ge 0$, an integrable $X - Y$ has the integral
$d \, P(\Omega)$, and for $d > 0$ the equality $P(X > Y) = P(X < Y)$ holds exactly when
$P(0 \le X - Y \le 2d) = 0$.** Let $P$ be a finite measure, $X$, $Y$ measurable real functions and
$d \ge 0$ a real number such that $X - Y - d$ and $d - (X - Y)$ have the same image measure under
$P$. Then $P(X > Y) - P(X < Y) = P(0 < X - Y \le 2d)$, so $P(X < Y) \le P(X > Y)$. If $X - Y$ is
integrable, then $\int (X - Y) \, dP = d \, P(\Omega)$. If $d > 0$, then $P(X > Y) = P(X < Y)$
exactly when $P(0 \le X - Y \le 2d) = 0$.

Source: derived here. In the special case $d = 0$ of an atomless probability law, the equality
$P(X > Y) = P(X < Y)$ also follows from the one-observation cases of the null laws of the Wilcoxon
signed-rank test and of the sign test, which give $1/2$ for both: F. Wilcoxon, *Individual
comparisons by ranking methods*, Biometrics Bull. 1 (1945), 80–83, for the signed-rank null, whose
continuous symmetric form extends its normal null; C. Geyer, *Nonparametric Tests and Confidence
Intervals*, §§1.1–1.2, and Penn State STAT 500, Lesson 11, *The Sign Test*, for the sign test (not
read; unverified). -/
theorem symmetric_differences {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {d : ℝ} (hd : 0 ≤ d)
    (hsym : P.map (fun ω ↦ X ω - Y ω - d) = P.map (fun ω ↦ d - (X ω - Y ω))) :
    P.real {ω | Y ω < X ω} - P.real {ω | X ω < Y ω} =
        P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} ∧
      P.real {ω | X ω < Y ω} ≤ P.real {ω | Y ω < X ω} ∧
      (Integrable (fun ω ↦ X ω - Y ω) P → ∫ ω, X ω - Y ω ∂P = d * P.real Set.univ) ∧
      (0 < d → (P.real {ω | Y ω < X ω} = P.real {ω | X ω < Y ω} ↔
        P.real {ω | 0 ≤ X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} = 0)) := by
  have hD : Measurable (fun ω ↦ X ω - Y ω) := hX.sub hY
  have hDl : Measurable (fun ω ↦ X ω - Y ω - d) := hD.sub measurable_const
  have hDr : Measurable (fun ω ↦ d - (X ω - Y ω)) := measurable_const.sub hD
  -- events about `D - d` have the probabilities of the same events about `d - D`
  have hmirror : ∀ s : Set ℝ, MeasurableSet s →
      P.real ((fun ω ↦ X ω - Y ω - d) ⁻¹' s) = P.real ((fun ω ↦ d - (X ω - Y ω)) ⁻¹' s) :=
    fun s hs ↦ by rw [← map_measureReal_apply hDl hs, hsym, map_measureReal_apply hDr hs]
  have hloss : P.real {ω | X ω < Y ω} = P.real {ω | 2 * d < X ω - Y ω} := by
    have h := hmirror (Set.Iio (-d)) measurableSet_Iio
    have e1 : (fun ω ↦ X ω - Y ω - d) ⁻¹' Set.Iio (-d) = {ω | X ω < Y ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    have e2 : (fun ω ↦ d - (X ω - Y ω)) ⁻¹' Set.Iio (-d) = {ω | 2 * d < X ω - Y ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rwa [e1, e2] at h
  have hwin : P.real {ω | Y ω < X ω} =
      P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} + P.real {ω | 2 * d < X ω - Y ω} := by
    have e : {ω | Y ω < X ω} =
        {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} ∪ {ω | 2 * d < X ω - Y ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        by_cases h2 : X ω - Y ω ≤ 2 * d
        · exact Or.inl ⟨by linarith, h2⟩
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · linarith [h.1]
        · linarith
    rw [e, measureReal_union _ (measurableSet_lt measurable_const hD)]
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith [h1.2]
  have hitem1 : P.real {ω | Y ω < X ω} - P.real {ω | X ω < Y ω} =
      P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} := by
    rw [hwin, hloss]
    ring
  have hnn : 0 ≤ P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} := measureReal_nonneg
  refine ⟨hitem1, by linarith, fun hint ↦ ?_, fun hd0 ↦ ?_⟩
  · have hmap : ∫ ω, X ω - Y ω - d ∂P = ∫ ω, d - (X ω - Y ω) ∂P := by
      have e1 : ∫ ω, X ω - Y ω - d ∂P = ∫ y, y ∂(P.map (fun ω ↦ X ω - Y ω - d)) :=
        (integral_map hDl.aemeasurable aestronglyMeasurable_id).symm
      have e2 : ∫ ω, d - (X ω - Y ω) ∂P = ∫ y, y ∂(P.map (fun ω ↦ d - (X ω - Y ω))) :=
        (integral_map hDr.aemeasurable aestronglyMeasurable_id).symm
      rw [e1, e2, hsym]
    rw [integral_sub hint (integrable_const d), integral_sub (integrable_const d) hint,
      integral_const, smul_eq_mul] at hmap
    linarith
  · -- the events `0 < D ≤ 2d` and `0 ≤ D < 2d` are mirror images
    have hsame : P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} =
        P.real {ω | 0 ≤ X ω - Y ω ∧ X ω - Y ω < 2 * d} := by
      have h := hmirror (Set.Ioc (-d) d) measurableSet_Ioc
      have e1 : (fun ω ↦ X ω - Y ω - d) ⁻¹' Set.Ioc (-d) d =
          {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have e2 : (fun ω ↦ d - (X ω - Y ω)) ⁻¹' Set.Ioc (-d) d =
          {ω | 0 ≤ X ω - Y ω ∧ X ω - Y ω < 2 * d} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [e1, e2] at h
    constructor
    · intro heq
      have h0 : P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} = 0 := by linarith
      refine le_antisymm ?_ measureReal_nonneg
      calc P.real {ω | 0 ≤ X ω - Y ω ∧ X ω - Y ω ≤ 2 * d}
          ≤ P.real ({ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} ∪
              {ω | 0 ≤ X ω - Y ω ∧ X ω - Y ω < 2 * d}) := by
            refine measureReal_mono (fun ω h ↦ ?_)
            simp only [Set.mem_ofPred_eq, Set.mem_union] at h ⊢
            by_cases h1 : 0 < X ω - Y ω
            · exact Or.inl ⟨h1, h.2⟩
            · exact Or.inr ⟨h.1, by linarith⟩
        _ ≤ P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} +
              P.real {ω | 0 ≤ X ω - Y ω ∧ X ω - Y ω < 2 * d} := measureReal_union_le _ _
        _ = 0 := by rw [← hsame, h0, add_zero]
    · intro h0
      have h1 : P.real {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        have hsub : {ω | 0 < X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} ⊆
            {ω | 0 ≤ X ω - Y ω ∧ X ω - Y ω ≤ 2 * d} := fun ω h ↦ ⟨h.1.le, h.2⟩
        exact (measureReal_mono hsub).trans h0.le
      linarith

-- A uniform law on three real values is a probability measure.
private lemma isProbabilityMeasure_three (x y z : ℝ) :
    IsProbabilityMeasure ((3 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y +
      Measure.dirac z)) := by
  constructor
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

-- The mean of a uniform law on three real values.
private lemma integral_three (x y z : ℝ) :
    ∫ t, t ∂((3 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y + Measure.dirac z)) =
      (x + y + z) / 3 := by
  have hx : Integrable (fun t : ℝ ↦ t) (Measure.dirac x) := integrable_dirac eNorm_lt_top
  have hy : Integrable (fun t : ℝ ↦ t) (Measure.dirac y) := integrable_dirac eNorm_lt_top
  have hz : Integrable (fun t : ℝ ↦ t) (Measure.dirac z) := integrable_dirac eNorm_lt_top
  rw [integral_smul_measure, integral_add_measure (hx.add_measure hy) hz,
    integral_add_measure hx hy, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, smul_eq_mul]
  norm_num
  ring

-- The probability that the first of two independent uniform scores on three values is larger.
private lemma prod_three_apply (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    ((3 : ℝ≥0∞)⁻¹ • (Measure.dirac x₁ + Measure.dirac x₂ + Measure.dirac x₃)).prod
        ((3 : ℝ≥0∞)⁻¹ • (Measure.dirac y₁ + Measure.dirac y₂ + Measure.dirac y₃)) S =
      (3 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞)⁻¹ *
        (S.indicator 1 (x₁, y₁) + S.indicator 1 (x₁, y₂) + S.indicator 1 (x₁, y₃) +
          (S.indicator 1 (x₂, y₁) + S.indicator 1 (x₂, y₂) + S.indicator 1 (x₂, y₃)) +
          (S.indicator 1 (x₃, y₁) + S.indicator 1 (x₃, y₂) + S.indicator 1 (x₃, y₃)))) := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right]
  simp only [Measure.add_prod, Measure.prod_add, Measure.dirac_prod_dirac, smul_apply,
    add_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  ring

/-- **Three pairwise independent scores uniform on $\{2/9, 4/9, 1\}$, $\{1/9, 6/9, 8/9\}$ and
$\{3/9, 5/9, 7/9\}$ all have the mean $5/9$, each beats the next in the cycle with probability
$5/9$, and no three numbers order them as these probabilities above $1/2$ do.** Let $A$, $B$, $C$ be
real functions on a space with a measure $P$ whose image measures are the uniform laws on
$\{2/9, 4/9, 1\}$, on $\{1/9, 6/9, 8/9\}$ and on $\{3/9, 5/9, 7/9\}$, with $A$, $B$ independent,
$B$, $C$ independent and $C$, $A$ independent. Then
$\int A \, dP = \int B \, dP = \int C \, dP = 5/9$ and $P(A > B) = P(B > C) = P(C > A) = 5/9$. For
all real numbers $s_A$, $s_B$, $s_C$ it is false that $s_A > s_B$ if $P(A > B) > 1/2$, $s_B > s_C$
if $P(B > C) > 1/2$ and $s_C > s_A$ if $P(C > A) > 1/2$.

Source: derived here; the three dice are folklore.
-/
theorem nontransitive_scores {P : Measure Ω} {A B C : Ω → ℝ}
    (hA : HasLaw A ((3 : ℝ≥0∞)⁻¹ • (Measure.dirac (2 / 9) + Measure.dirac (4 / 9) +
      Measure.dirac 1)) P)
    (hB : HasLaw B ((3 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 / 9) + Measure.dirac (6 / 9) +
      Measure.dirac (8 / 9))) P)
    (hC : HasLaw C ((3 : ℝ≥0∞)⁻¹ • (Measure.dirac (3 / 9) + Measure.dirac (5 / 9) +
      Measure.dirac (7 / 9))) P)
    (hAB : IndepFun A B P) (hBC : IndepFun B C P) (hCA : IndepFun C A P) :
    ∫ ω, A ω ∂P = 5 / 9 ∧ ∫ ω, B ω ∂P = 5 / 9 ∧ ∫ ω, C ω ∂P = 5 / 9 ∧
      P.real {ω | B ω < A ω} = 5 / 9 ∧ P.real {ω | C ω < B ω} = 5 / 9 ∧
      P.real {ω | A ω < C ω} = 5 / 9 ∧
      ∀ sA sB sC : ℝ, ¬ ((1 / 2 < P.real {ω | B ω < A ω} → sB < sA) ∧
        (1 / 2 < P.real {ω | C ω < B ω} → sC < sB) ∧
        (1 / 2 < P.real {ω | A ω < C ω} → sA < sC)) := by
  have := isProbabilityMeasure_three (2 / 9) (4 / 9) 1
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  -- the probability of `V < U` for two independent scores with these laws
  have hpair : ∀ {U V : Ω → ℝ} {μ ν : Measure ℝ}, HasLaw U μ P → HasLaw V ν P →
      IndepFun U V P → P {ω | V ω < U ω} = (μ.prod ν) {p : ℝ × ℝ | p.2 < p.1} := by
    intro U V μ ν hU hV hUV
    rw [← hU.map_eq, ← hV.map_eq, ← hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable,
      Measure.map_apply_of_aemeasurable (hU.aemeasurable.prodMk hV.aemeasurable) hS]
    rfl
  have hAB' : P.real {ω | B ω < A ω} = 5 / 9 := by
    rw [measureReal_def, hpair hA hB hAB, prod_three_apply _ _ _ _ _ _ hS]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    norm_num
  have hBC' : P.real {ω | C ω < B ω} = 5 / 9 := by
    rw [measureReal_def, hpair hB hC hBC, prod_three_apply _ _ _ _ _ _ hS]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    norm_num
  have hCA' : P.real {ω | A ω < C ω} = 5 / 9 := by
    rw [measureReal_def, hpair hC hA hCA, prod_three_apply _ _ _ _ _ _ hS]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    norm_num
  refine ⟨?_, ?_, ?_, hAB', hBC', hCA', fun sA sB sC ⟨h1, h2, h3⟩ ↦ ?_⟩
  · rw [hA.integral_eq, integral_three]
    norm_num
  · rw [hB.integral_eq, integral_three]
    norm_num
  · rw [hC.integral_eq, integral_three]
    norm_num
  · have e1 := h1 (by rw [hAB']; norm_num)
    have e2 := h2 (by rw [hBC']; norm_num)
    have e3 := h3 (by rw [hCA']; norm_num)
    linarith

-- The strong law for the share of the differences in a measurable set.
open scoped Classical in
private lemma ae_tendsto_share {P : Measure Ω} [IsFiniteMeasure P] {D : ℕ → Ω → ℝ}
    (hD : ∀ k, Measurable (D k)) (hindep : Pairwise fun j k ↦ IndepFun (D j) (D k) P)
    (hident : ∀ k, IdentDistrib (D k) (D 0) P P) {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (((range n).filter fun k ↦ D k ω ∈ s).card : ℝ) / n) atTop
      (𝓝 (P.real {ω | D 0 ω ∈ s})) := by
  have hf : Measurable (s.indicator fun _ : ℝ ↦ (1 : ℝ)) := measurable_const.indicator hs
  have hint : Integrable (fun ω ↦ s.indicator (fun _ : ℝ ↦ (1 : ℝ)) (D 0 ω)) P :=
    Integrable.of_bound (hf.comp (hD 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        by_cases h : D 0 ω ∈ s <;> simp [h])
  have hlaw := strong_law_ae (fun k ω ↦ s.indicator (fun _ : ℝ ↦ (1 : ℝ)) (D k ω)) hint
    (fun j k hjk ↦ (hindep hjk).comp hf hf) (fun k ↦ (hident k).comp hf)
  have hmean : ∫ ω, s.indicator (fun _ : ℝ ↦ (1 : ℝ)) (D 0 ω) ∂P = P.real {ω | D 0 ω ∈ s} := by
    have e : (fun ω ↦ s.indicator (fun _ : ℝ ↦ (1 : ℝ)) (D 0 ω)) =
        {ω | D 0 ω ∈ s}.indicator fun _ ↦ (1 : ℝ) := by
      funext ω
      by_cases h : D 0 ω ∈ s <;> simp [h]
    rw [e, integral_indicator_const _ (show MeasurableSet {ω | D 0 ω ∈ s} from hD 0 hs),
      smul_eq_mul, mul_one]
  filter_upwards [hlaw] with ω hω
  rw [hmean] at hω
  refine hω.congr fun n ↦ ?_
  have e : ∑ k ∈ range n, s.indicator (fun _ : ℝ ↦ (1 : ℝ)) (D k ω) =
      (((range n).filter fun k ↦ D k ω ∈ s).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : D k ω ∈ s <;> simp [h]
  rw [e, smul_eq_mul, div_eq_inv_mul]

/-- **If the differences $X_k - Y_k$ of measurable scores are pairwise independent and identically
distributed under a finite measure $P$ and $X_0 - Y_0$ is integrable, then almost everywhere the
share of wins minus the share of losses among the first $n$ questions tends to
$P(X_0 > Y_0) - P(X_0 < Y_0)$ and the average difference tends to $\int (X_0 - Y_0) \, dP$, and if
the first limit is positive and the second negative, then almost everywhere, for all large $n$, wins
outnumber losses and the total score of the first model is the smaller.** Let $P$ be a finite
measure and $X_k$, $Y_k$ ($k \in \mathbb{N}$) measurable real functions such that the differences
$X_k - Y_k$ are pairwise independent and have the image measure of $X_0 - Y_0$, and $X_0 - Y_0$ is
integrable; write $w = P(X_0 > Y_0)$ and $l = P(X_0 < Y_0)$. Then almost everywhere
$\bigl(\#\{k < n : X_k > Y_k\} - \#\{k < n : X_k < Y_k\}\bigr)/n \to w - l$ and
$\frac1n \sum_{k < n} (X_k - Y_k) \to \int (X_0 - Y_0) \, dP$. If $l < w$ and
$\int (X_0 - Y_0) \, dP < 0$, then almost everywhere, for all large $n$,
$\#\{k < n : X_k < Y_k\} < \#\{k < n : X_k > Y_k\}$ and $\sum_{k < n} X_k < \sum_{k < n} Y_k$.

Source: derived here, except that for a probability measure the first two limits are applications of
the strong law of large numbers for pairwise independent, identically distributed, integrable random
variables, applied to the indicators of the positive and of the negative differences and to the
differences themselves: N. Etemadi, *An Elementary Proof of the Strong Law of Large Numbers*,
Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 55 (1981), 119–122, Theorem 1 (not
read; unverified). The eventual strict comparison follows from the signs of the two limits. -/
theorem more_questions {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun j k ↦
      IndepFun (fun ω ↦ X j ω - Y j ω) (fun ω ↦ X k ω - Y k ω) P)
    (hident : ∀ k, IdentDistrib (fun ω ↦ X k ω - Y k ω) (fun ω ↦ X 0 ω - Y 0 ω) P P)
    (hint : Integrable (fun ω ↦ X 0 ω - Y 0 ω) P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (((range n).filter fun k ↦ Y k ω < X k ω).card -
        ((range n).filter fun k ↦ X k ω < Y k ω).card : ℝ) / n) atTop
        (𝓝 (P.real {ω | Y 0 ω < X 0 ω} - P.real {ω | X 0 ω < Y 0 ω}))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (X k ω - Y k ω)) / n) atTop
        (𝓝 (∫ ω, X 0 ω - Y 0 ω ∂P))) ∧
      (P.real {ω | X 0 ω < Y 0 ω} < P.real {ω | Y 0 ω < X 0 ω} →
        ∫ ω, X 0 ω - Y 0 ω ∂P < 0 → ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          ((range n).filter fun k ↦ X k ω < Y k ω).card <
              ((range n).filter fun k ↦ Y k ω < X k ω).card ∧
            ∑ k ∈ range n, X k ω < ∑ k ∈ range n, Y k ω) := by
  have hD : ∀ k, Measurable (fun ω ↦ X k ω - Y k ω) := fun k ↦ (hX k).sub (hY k)
  have hwin := ae_tendsto_share hD hindep hident (s := Set.Ioi 0) measurableSet_Ioi
  have hloss := ae_tendsto_share hD hindep hident (s := Set.Iio 0) measurableSet_Iio
  have ewin : ∀ (n : ℕ) (ω : Ω), (range n).filter (fun k ↦ X k ω - Y k ω ∈ Set.Ioi 0) =
      (range n).filter fun k ↦ Y k ω < X k ω := fun n ω ↦ by
    refine Finset.filter_congr fun k _ ↦ ?_
    simp only [Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have eloss : ∀ (n : ℕ) (ω : Ω), (range n).filter (fun k ↦ X k ω - Y k ω ∈ Set.Iio 0) =
      (range n).filter fun k ↦ X k ω < Y k ω := fun n ω ↦ by
    refine Finset.filter_congr fun k _ ↦ ?_
    simp only [Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have pwin : P.real {ω | X 0 ω - Y 0 ω ∈ Set.Ioi 0} = P.real {ω | Y 0 ω < X 0 ω} := by
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have ploss : P.real {ω | X 0 ω - Y 0 ω ∈ Set.Iio 0} = P.real {ω | X 0 ω < Y 0 ω} := by
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have item1 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (((range n).filter fun k ↦ Y k ω < X k ω).card -
        ((range n).filter fun k ↦ X k ω < Y k ω).card : ℝ) / n) atTop
      (𝓝 (P.real {ω | Y 0 ω < X 0 ω} - P.real {ω | X 0 ω < Y 0 ω})) := by
    filter_upwards [hwin, hloss] with ω h1 h2
    rw [pwin] at h1
    rw [ploss] at h2
    refine (h1.sub h2).congr fun n ↦ ?_
    rw [ewin, eloss, div_sub_div_same]
  have item2 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (X k ω - Y k ω)) / n) atTop
      (𝓝 (∫ ω, X 0 ω - Y 0 ω ∂P)) := by
    filter_upwards [strong_law_ae (fun k ω ↦ X k ω - Y k ω) hint hindep hident] with ω hω
    refine hω.congr fun n ↦ ?_
    rw [smul_eq_mul, div_eq_inv_mul]
  refine ⟨item1, item2, fun hlw hE ↦ ?_⟩
  filter_upwards [item1, item2] with ω h1 h2
  have e1 := h1.eventually (lt_mem_nhds (by linarith : (0 : ℝ) <
    P.real {ω | Y 0 ω < X 0 ω} - P.real {ω | X 0 ω < Y 0 ω}))
  have e2 := h2.eventually (gt_mem_nhds hE)
  filter_upwards [e1, e2] with n hn1 hn2
  constructor
  · rcases div_pos_iff.1 hn1 with ⟨ha, -⟩ | ⟨-, hb⟩
    · exact_mod_cast (by linarith : (((range n).filter fun k ↦ X k ω < Y k ω).card : ℝ) <
        ((range n).filter fun k ↦ Y k ω < X k ω).card)
    · exact absurd hb (not_lt.2 (Nat.cast_nonneg n))
  · rcases div_neg_iff.1 hn2 with ⟨-, hb⟩ | ⟨ha, -⟩
    · exact absurd hb (not_lt.2 (Nat.cast_nonneg n))
    · rw [Finset.sum_sub_distrib] at ha
      linarith

end MathlibExt.Probability.Statistics.WinRateAndMeanScore
