/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.ThinkingTime
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the time spent on a question

The examples check the exact numbers for $w = 1$, $a = 2$, $c = 1/2$, the edge $wa = c$, the
longest time at $a = ec/w$, the mean time and the mean values for the exponential law of rate $2$,
the mean $1/a$ of the exponential law recovered from the value of never stopping, one question with
a total time, two questions of which one takes the whole of a small total, and two equal questions
that share the time equally.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Decision.ThinkingTime

open MathlibExt.Probability.Decision.ThinkingTime MeasureTheory ProbabilityTheory

/-- For $w = 1$, $a = 2$ and $c = 1/2$: $t^* = (\log 4)/2$, the best value without the check is
$3/4 - (\log 4)/4$, the best value with it is $3/4$, and their difference is
$c\,t^* = (\log 4)/4$. -/
theorem values_for_rate_two :
    bestTime 1 2 (1 / 2) = Real.log 4 / 2 ∧
    fixedValue 1 2 (1 / 2) (bestTime 1 2 (1 / 2)) = 3 / 4 - Real.log 4 / 4 ∧
    max 0 (1 - (1 / 2 : ℝ) / 2) = 3 / 4 ∧
    max 0 (1 - (1 / 2 : ℝ) / 2) - fixedValue 1 2 (1 / 2) (bestTime 1 2 (1 / 2)) =
      Real.log 4 / 4 := by
  obtain ⟨-, -, h3, -⟩ := best_fixed_time (w := 1) (a := 2) (c := 1 / 2) one_pos two_pos
    (by norm_num)
  obtain ⟨hb, hv⟩ := h3 (by norm_num)
  have h4 : (1 : ℝ) * 2 / (1 / 2) = 4 := by norm_num
  rw [h4] at hb hv
  have hd := (check_worth (w := 1) (c := 1 / 2) two_pos).2.2 one_pos (by norm_num)
  refine ⟨hb, by rw [hv]; ring, by norm_num, ?_⟩
  rw [hd, hb]
  ring

/-- At the edge $wa = c$, here $w = a = c = 1$: the best fixed time is $0$ with the value $0$,
stopping at the solution or at any time $t$ has the value $0$, and the check is worth $0$. -/
theorem edge_wa_eq_c :
    bestTime 1 1 1 = 0 ∧ fixedValue 1 1 1 (bestTime 1 1 1) = 0 ∧
    (∀ t, checkedValue 1 1 1 t = 0) ∧
    max 0 (1 - (1 : ℝ) / 1) - fixedValue 1 1 1 (bestTime 1 1 1) = 0 := by
  obtain ⟨-, -, -, h4⟩ := best_fixed_time (w := 1) (a := 1) (c := 1) one_pos one_pos one_pos
  obtain ⟨hb, hv⟩ := h4 (by norm_num)
  have hd := (check_worth (w := 1) (c := 1) one_pos).2.2 one_pos one_pos
  refine ⟨hb, hv, fun t => by simp [checkedValue], ?_⟩
  rw [hd, hb, mul_zero]

/-- For $w = c = 1$ the longest best fixed time, $1/e$, goes to the rate $a = e$, and the rate
$a = 1 = c/w$ gets no time. -/
theorem longest_time :
    bestTime 1 (Real.exp 1) 1 = 1 / Real.exp 1 ∧ bestTime 1 1 1 = 0 := by
  obtain ⟨h1, -, -, h4, -, -⟩ := time_and_difficulty (w := 1) (c := 1) one_pos one_pos
  have he : Real.exp 1 * 1 / 1 = Real.exp 1 := by ring
  rw [he, mul_one] at h4
  exact ⟨h4, h1 1 one_pos (by norm_num)⟩

/-- For the exponential law of rate $2$: the mean of $\min(\tau, 1)$ is $(1 - e^{-2})/2$, the
mean of $\min(\tau, 0)$ is $0$, stopping at the solution or at the time $1$ with $w = 1$ and
$c = 1/2$ has the mean value $(3/4)(1 - e^{-2})$, and never stopping before the solution has the
mean value $3/4$. -/
theorem rate_two_means :
    ∫ x, min x 1 ∂(expMeasure 2) = (1 - Real.exp (-2)) / 2 ∧
    ∫ x, min x 0 ∂(expMeasure 2) = 0 ∧
    ∫ x, ((Set.Iic 1).indicator (fun _ => (1 : ℝ)) x - 1 / 2 * min x 1) ∂(expMeasure 2) =
      3 / 4 * (1 - Real.exp (-2)) ∧
    ∫ x, (1 - 1 / 2 * x) ∂(expMeasure 2) = 3 / 4 := by
  obtain ⟨h1, h2, h3⟩ := until_solved (P := expMeasure 2) (τ := id) two_pos HasLaw.id 1 (1 / 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1 1 zero_le_one
    simp only [id, mul_one] at this
    exact this
  · have := h1 0 le_rfl
    simp only [id, mul_zero, neg_zero, Real.exp_zero] at this
    rw [this]; norm_num
  · have := h2 1 zero_le_one
    simp only [id, checkedValue, mul_one] at this
    rw [this]; norm_num
  · simp only [id] at h3
    rw [h3]; norm_num

/-- The mean $1/a$ of the exponential law of rate $a > 0$ is the value of never stopping before
the solution with $w = 0$ and $c = -1$. -/
theorem mean_from_never_stopping {a : ℝ} (ha : 0 < a) : ∫ x, x ∂(expMeasure a) = 1 / a := by
  have h := (until_solved (P := expMeasure a) (τ := id) ha HasLaw.id 0 (-1)).2.2
  simp only [id, zero_sub, neg_mul, one_mul, neg_neg] at h
  rw [h]; ring

/-- One question with values $w, a > 0$ and a total time $B > 0$: exactly one price $\lambda > 0$
gives the question the time $B$, and it receives all the time. -/
theorem one_question {w a B : ℝ} (hw : 0 < w) (ha : 0 < a) (hB : 0 < B) :
    ∃! lam, 0 < lam ∧ bestTime w a lam = B := by
  have h := (time_budget (ι := Unit) (w := fun _ => w) (a := fun _ => a) (fun _ => hw)
    (fun _ => ha)).2.1 B hB
  simpa using h

-- `e^{3/2} ≤ 10`, used for the second question of the example below.
private lemma exp_three_halves_le : Real.exp (3 / 2) ≤ 10 := by
  have h1 : Real.exp (3 / 2) ≤ Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos 1
  nlinarith

/-- Two questions with $w = 1/2$ and rates $3$ and $3/10$, and the price
$\lambda = (3/2)e^{-3/2}$: the first gets the time $1/2$ and the second none; this $\lambda$ is
the only one for the total $1/2$; the split $(1/2, 0)$ is the only best split of the total $1/2$;
and for a small enough total the second question gets no time at any price. -/
theorem two_questions :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → ℝ := ![3, 3 / 10]
    let lam : ℝ := 3 / 2 * Real.exp (-(3 / 2))
    (fun i => bestTime (w i) (a i) lam) = ![1 / 2, 0] ∧
    (∀ l, 0 < l → ∑ i, bestTime (w i) (a i) l = 1 / 2 → l = lam) ∧
    (∀ t : Fin 2 → ℝ, (∀ i, 0 ≤ t i) → t 0 + t 1 ≤ 1 / 2 → t ≠ ![1 / 2, 0] →
      totalValue w a t < totalValue w a ![1 / 2, 0]) ∧
    ∃ B₀, 0 < B₀ ∧ ∀ l, 0 < l → ∑ i, bestTime (w i) (a i) l ≤ B₀ →
      bestTime (w 1) (a 1) l = 0 := by
  intro w a lam
  have hw : ∀ i, 0 < w i := fun i => by fin_cases i <;> norm_num [w]
  have ha : ∀ i, 0 < a i := fun i => by fin_cases i <;> norm_num [a]
  obtain ⟨-, h2, h3, -, h5⟩ := time_budget hw ha
  have hlam : 0 < lam := by positivity
  have hb0 : bestTime (1 / 2) 3 lam = 1 / 2 := by
    have : (1 / 2 : ℝ) * 3 / lam = Real.exp (3 / 2) := by
      simp only [lam, Real.exp_neg]; field_simp
    rw [bestTime, this, Real.log_exp]; norm_num
  have hb1 : bestTime (1 / 2) (3 / 10) lam = 0 := by
    have hle : (1 / 2 : ℝ) * (3 / 10) / lam ≤ 1 := by
      rw [div_le_one hlam]
      simp only [lam, Real.exp_neg]
      rw [show (3 : ℝ) / 2 * (Real.exp (3 / 2))⁻¹ = 3 / 2 / Real.exp (3 / 2) by ring,
        le_div_iff₀ (Real.exp_pos _)]
      nlinarith [exp_three_halves_le]
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (by positivity) hle) (by norm_num))
  have hfun : (fun i => bestTime (w i) (a i) lam) = ![1 / 2, 0] := by
    funext i; fin_cases i
    · exact hb0
    · exact hb1
  have hsum : ∑ i, bestTime (w i) (a i) lam = 1 / 2 := by
    rw [Fin.sum_univ_two]
    change bestTime (1 / 2) 3 lam + bestTime (1 / 2) (3 / 10) lam = 1 / 2
    rw [hb0, hb1]; norm_num
  refine ⟨hfun, fun l hl hl2 => ?_, fun t ht htsum hne => ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := h2 (1 / 2) (by norm_num)
    exact (hy l ⟨hl, hl2⟩).trans (hy lam ⟨hlam, hsum⟩).symm
  · have := h3 lam hlam t ht (by rw [hsum, Fin.sum_univ_two]; exact htsum) (by rw [hfun]; exact hne)
    rwa [hfun] at this
  · obtain ⟨B₀, hB₀, hB⟩ := h5 0 (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · norm_num [w, a])
    exact ⟨B₀, hB₀, fun l hl hl2 => hB l hl hl2 1 (by decide)⟩

/-- Two equal questions with $w = a = 1$ and the total time $2$: the price $\lambda = e^{-1}$ gives
each the time $1$, and the equal split is the only best split. -/
theorem equal_questions :
    let w : Fin 2 → ℝ := ![1, 1]
    (fun i => bestTime (w i) (w i) (Real.exp (-1))) = ![1, 1] ∧
    ∀ t : Fin 2 → ℝ, (∀ i, 0 ≤ t i) → t 0 + t 1 ≤ 2 → t ≠ ![1, 1] →
      totalValue w w t < totalValue w w ![1, 1] := by
  intro w
  have hw : ∀ i, 0 < w i := fun i => by fin_cases i <;> norm_num [w]
  obtain ⟨-, -, h3, -, -⟩ := time_budget hw hw
  have hb : bestTime 1 1 (Real.exp (-1)) = 1 := by
    rw [bestTime, show (1 : ℝ) * 1 / Real.exp (-1) = Real.exp 1 by
      rw [Real.exp_neg]; field_simp, Real.log_exp]
    norm_num
  have hfun : (fun i => bestTime (w i) (w i) (Real.exp (-1))) = ![1, 1] := by
    funext i; fin_cases i <;> exact hb
  refine ⟨hfun, fun t ht htsum hne => ?_⟩
  have := h3 (Real.exp (-1)) (Real.exp_pos _) t ht
    (by rw [hfun, Fin.sum_univ_two]; norm_num; exact htsum) (by rw [hfun]; exact hne)
  rwa [hfun] at this

end MathlibExtTest.Probability.Decision.ThinkingTime
