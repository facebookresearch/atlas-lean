/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WinRateAndMeanScore
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open MathlibExt.Probability.Statistics.WinRateAndMeanScore

namespace MathlibExtTest.Probability.Statistics.WinRateAndMeanScore

/-! ### Finitely many questions with given masses -/

/-- The probability measure on `Fin n` that gives the question `i` the mass `max (p i) 0`, which is
`p i` when the entries are nonnegative. -/
noncomputable def massLaw {n : ℕ} (p : Fin n → ℝ) (h : ∑ i, ENNReal.ofReal (p i) = 1) :
    Measure (Fin n) :=
  (PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) h).toMeasure

instance {n : ℕ} (p : Fin n → ℝ) (h : ∑ i, ENNReal.ofReal (p i) = 1) :
    IsProbabilityMeasure (massLaw p h) := by
  unfold massLaw
  infer_instance

lemma massLaw_real {n : ℕ} {p : Fin n → ℝ} (h : ∑ i, ENNReal.ofReal (p i) = 1)
    (hp : ∀ i, 0 ≤ p i) (S : Set (Fin n)) : (massLaw p h).real S = ∑ i, S.indicator p i := by
  rw [measureReal_def, massLaw, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun i _ ↦ by
      by_cases hi : i ∈ S <;> simp [hi])]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi, hp i]

lemma massLaw_integral {n : ℕ} {p : Fin n → ℝ} (h : ∑ i, ENNReal.ofReal (p i) = 1)
    (hp : ∀ i, 0 ≤ p i) (f : Fin n → ℝ) : ∫ i, f i ∂(massLaw p h) = ∑ i, p i * f i := by
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [massLaw_real h hp, smul_eq_mul]
  congr 1
  rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

lemma sum_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    ∑ i, ENNReal.ofReal ((![a, b, c] : Fin 3 → ℝ) i) = 1 := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by linarith) hc, h, ENNReal.ofReal_one]

lemma sum_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    ∑ i, ENNReal.ofReal ((![a, b] : Fin 2 → ℝ) i) = 1 := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_add ha hb, h, ENNReal.ofReal_one]

/-! ### The win rate and the condition of the three-point construction -/

-- For a probability measure and measurable scores, the win rate counts a tie as half a win.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) :
    winRate P X Y = P.real {ω | Y ω < X ω} + P.real {ω | X ω = Y ω} / 2 := by
  have hW := measurableSet_lt hY hX
  have hL := measurableSet_lt hX hY
  have hT : MeasurableSet {ω | X ω = Y ω} := measurableSet_eq_fun hX hY
  have hcover : Set.univ = ({ω | Y ω < X ω} ∪ {ω | X ω < Y ω}) ∪ {ω | X ω = Y ω} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    rcases lt_trichotomy (X ω) (Y ω) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hsum : P.real {ω | Y ω < X ω} + P.real {ω | X ω < Y ω} + P.real {ω | X ω = Y ω} = 1 := by
    rw [← probReal_univ (μ := P), hcover, measureReal_union _ hT, measureReal_union _ hL]
    · rw [Set.disjoint_left]
      intro ω h1 h2
      exact lt_asymm h1 h2
    · rw [Set.disjoint_left]
      rintro ω (h1 | h1) h2
      · exact h1.ne' h2
      · exact h1.ne h2
  rw [winRate]
  linarith

-- For a probability measure the condition `w + l ≤ 1` of the three-point construction holds.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) :
    P.real {ω | Y ω < X ω} + P.real {ω | X ω < Y ω} ≤ 1 := by
  rw [← measureReal_union _ (measurableSet_lt hX hY)]
  · exact measureReal_le_one
  · rw [Set.disjoint_left]
    intro ω h1 h2
    exact lt_asymm h1 h2

/-! ### Right or wrong answers -/

-- Three questions with masses 1/2, 1/4, 1/4; the first model is right on the first two, the
-- second model on the last two. The mean scores are 3/4 and 1/2, so the probability of a win
-- minus the probability of a loss is 1/4 and the win rate is 5/8.
example :
    let P := massLaw ![1 / 2, 1 / 4, 1 / 4]
      (sum_three _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    P.real {i | (![0, 1, 1] : Fin 3 → ℝ) i < ![1, 1, 0] i} -
        P.real {i | (![1, 1, 0] : Fin 3 → ℝ) i < ![0, 1, 1] i} = 1 / 4 ∧
      winRate P ![1, 1, 0] ![0, 1, 1] = 5 / 8 := by
  intro P
  have hp : ∀ i, 0 ≤ (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨h1, h2⟩ := right_or_wrong (P := P) (X := ![1, 1, 0]) (Y := ![0, 1, 1])
    (measurable_of_finite _) (measurable_of_finite _)
    (Eventually.of_forall fun i ↦ by fin_cases i <;> simp)
    (Eventually.of_forall fun i ↦ by fin_cases i <;> simp)
  simp only [P, massLaw_integral _ hp, Fin.sum_univ_three] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-! ### Graded scores -/

-- A win rate of 9/10 with a negative mean difference: the first model wins the first question
-- (mass 9/10) by 1/10 and loses the second question (mass 1/10) by 1.
example :
    let P := massLaw ![9 / 10, 1 / 10] (sum_two _ _ (by norm_num) (by norm_num) (by norm_num))
    let X : Fin 2 → ℝ := ![1 / 10, 0]
    let Y : Fin 2 → ℝ := ![0, 1]
    P.real {i | Y i < X i} = 9 / 10 ∧ P.real {i | X i < Y i} = 1 / 10 ∧
      winRate P X Y = 9 / 10 ∧ ∫ i, X i - Y i ∂P = -1 / 100 := by
  intro P X Y
  have hp : ∀ i, 0 ≤ (![9 / 10, 1 / 10] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hw : P.real {i | Y i < X i} = 9 / 10 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  have hl : P.real {i | X i < Y i} = 1 / 10 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  refine ⟨hw, hl, ?_, ?_⟩
  · rw [winRate, hw, hl]
    norm_num
  · simp only [P, massLaw_integral _ hp, Fin.sum_univ_two]
    norm_num [X, Y]

-- With the probabilities of a win 9/10 and of a loss 1/10, every mean difference strictly
-- between -1/10 and 9/10 occurs on three questions, here the mean difference -1/20.
example : ∃ (Q : Measure (Fin 3)) (_ : IsProbabilityMeasure Q) (X' Y' : Fin 3 → ℝ),
    (∀ q, X' q ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, Y' q ∈ Set.Icc (0 : ℝ) 1) ∧
    Q.real {q | Y' q < X' q} = 9 / 10 ∧ Q.real {q | X' q < Y' q} = 1 / 10 ∧
    ∫ q, X' q - Y' q ∂Q = -1 / 20 := by
  have hp : ∀ i, 0 ≤ (![9 / 10, 1 / 10] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  let P := massLaw ![9 / 10, 1 / 10] (sum_two _ _ (by norm_num) (by norm_num) (by norm_num))
  let X : Fin 2 → ℝ := ![1 / 10, 0]
  let Y : Fin 2 → ℝ := ![0, 1]
  have hw : P.real {i | Y i < X i} = 9 / 10 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  have hl : P.real {i | X i < Y i} = 1 / 10 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  obtain ⟨-, -, -, -, hattain⟩ := graded_scores (P := P) (X := X) (Y := Y)
    (measurable_of_finite _) (measurable_of_finite _)
    (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num [X])
    (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num [Y])
  rw [hw, hl] at hattain
  obtain ⟨Q, hQ, X', Y', h1, h2, h3, h4, h5⟩ :=
    hattain (by norm_num) (-1 / 20) (by norm_num) (by norm_num)
  exact ⟨Q, hQ, X', Y', h1, h2, h3, h4, h5⟩

-- Ties only: when the second score is the first one, the masses of wins and of losses are 0, the
-- win rate is 1/2 and the bounds force the integral of the difference to be 0.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ)
    (hX : Measurable X) (hX01 : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) :
    winRate P X X = 1 / 2 ∧ ∫ ω, X ω - X ω ∂P = 0 := by
  obtain ⟨h1, h2, -, -, -⟩ := graded_scores hX hX hX01 hX01
  have h0 : P.real {ω | X ω < X ω} = 0 := by simp
  rw [h0] at h1 h2
  refine ⟨?_, by linarith⟩
  rw [winRate, h0]
  norm_num

/-! ### Comparable sizes -/

-- Grades from 1 to 10: nonzero differences have sizes between 1 and 9, so nine wins for each
-- loss guarantee a mean difference at least 0.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hsize : ∀ᵐ ω ∂P, X ω ≠ Y ω → 1 ≤ |X ω - Y ω| ∧ |X ω - Y ω| ≤ 9)
    (hratio : 9 * P.real {ω | X ω < Y ω} ≤ P.real {ω | Y ω < X ω}) :
    0 ≤ ∫ ω, X ω - Y ω ∂P := by
  obtain ⟨-, -, h, -, -⟩ := comparable_sizes hX hY hsize
  exact h (by linarith)

-- Eight wins for each loss are not enough with grades from 1 to 10: winning by 1 with
-- probability 8/10 and losing by 9 with probability 1/10 gives the mean difference -1/10, the
-- lower bound a w - b l with a = 1 and b = 9.
example :
    let P := massLaw ![8 / 10, 1 / 10, 1 / 10]
      (sum_three _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    let X : Fin 3 → ℝ := ![2, 1, 5]
    let Y : Fin 3 → ℝ := ![1, 10, 5]
    P.real {i | Y i < X i} = 8 * P.real {i | X i < Y i} ∧ ∫ i, X i - Y i ∂P = -1 / 10 := by
  intro P X Y
  have hp : ∀ i, 0 ≤ (![8 / 10, 1 / 10, 1 / 10] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hw : P.real {i | Y i < X i} = 8 / 10 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_three, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  have hl : P.real {i | X i < Y i} = 1 / 10 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_three, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  have hsize : ∀ᵐ i ∂P, X i ≠ Y i → (1 : ℝ) ≤ |X i - Y i| ∧ |X i - Y i| ≤ 9 :=
    Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num [X, Y, abs_of_nonneg]
  obtain ⟨-, -, -, hlow, -⟩ := comparable_sizes (P := P) (measurable_of_finite X)
    (measurable_of_finite Y) hsize
  have hmean := hlow (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num [X, Y])
    (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num [X, Y])
  rw [hw, hl] at hmean
  refine ⟨by rw [hw, hl]; norm_num, by rw [hmean]; norm_num⟩

/-! ### Symmetric differences -/

-- The difference is -1/4 or 3/4 with probability 1/2 each, symmetric about d = 1/4: the
-- probabilities of a win and of a loss are equal although the mean difference is 1/4 > 0,
-- because no difference lies in [0, 2d] = [0, 1/2].
example :
    let P := massLaw ![1 / 2, 1 / 2] (sum_two _ _ (by norm_num) (by norm_num) (by norm_num))
    let X : Fin 2 → ℝ := ![0, 3 / 4]
    let Y : Fin 2 → ℝ := ![1 / 4, 0]
    P.real {i | Y i < X i} = P.real {i | X i < Y i} ∧
      P.real {i | 0 ≤ X i - Y i ∧ X i - Y i ≤ 2 * (1 / 4)} = 0 ∧
      ∫ i, X i - Y i ∂P = 1 / 4 := by
  intro P X Y
  have hp : ∀ i, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hsym : P.map (fun i ↦ X i - Y i - 1 / 4) = P.map (fun i ↦ 1 / 4 - (X i - Y i)) := by
    ext s hs
    rw [Measure.map_apply (measurable_of_finite _) hs,
      Measure.map_apply (measurable_of_finite _) hs]
    classical
    simp only [P, massLaw, PMF.toMeasure_apply_fintype, Fin.sum_univ_two, Set.indicator_apply,
      Set.mem_preimage]
    norm_num [X, Y]
    rw [add_comm]
  obtain ⟨-, -, hmean, hiff⟩ := symmetric_differences (P := P) (measurable_of_finite X)
    (measurable_of_finite Y) (by norm_num) hsym
  have hzero : P.real {i | 0 ≤ X i - Y i ∧ X i - Y i ≤ 2 * (1 / 4)} = 0 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  refine ⟨(hiff (by norm_num)).2 hzero, hzero, ?_⟩
  rw [hmean (Integrable.of_finite), probReal_univ]
  norm_num

-- The difference is 0 or 1 with probability 1/2 each, symmetric about d = 1/2: the probability of a
-- win minus that of a loss is P(0 < D ≤ 1) = 1/2, while P(0 ≤ D ≤ 1) = 1, so the left endpoint
-- has to be left out.
example :
    let P := massLaw ![1 / 2, 1 / 2] (sum_two _ _ (by norm_num) (by norm_num) (by norm_num))
    let X : Fin 2 → ℝ := ![0, 1]
    let Y : Fin 2 → ℝ := ![0, 0]
    P.real {i | Y i < X i} - P.real {i | X i < Y i} = 1 / 2 ∧
      P.real {i | 0 < X i - Y i ∧ X i - Y i ≤ 2 * (1 / 2)} = 1 / 2 ∧
      P.real {i | 0 ≤ X i - Y i ∧ X i - Y i ≤ 2 * (1 / 2)} = 1 := by
  intro P X Y
  have hp : ∀ i, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hsym : P.map (fun i ↦ X i - Y i - 1 / 2) = P.map (fun i ↦ 1 / 2 - (X i - Y i)) := by
    ext s hs
    rw [Measure.map_apply (measurable_of_finite _) hs,
      Measure.map_apply (measurable_of_finite _) hs]
    classical
    simp only [P, massLaw, PMF.toMeasure_apply_fintype, Fin.sum_univ_two, Set.indicator_apply,
      Set.mem_preimage]
    norm_num [X, Y]
    rw [add_comm]
  obtain ⟨hdiff, -, -, -⟩ := symmetric_differences (P := P) (measurable_of_finite X)
    (measurable_of_finite Y) (by norm_num) hsym
  have hhalf : P.real {i | 0 < X i - Y i ∧ X i - Y i ≤ 2 * (1 / 2)} = 1 / 2 := by
    simp only [P, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [X, Y]
  refine ⟨hdiff.trans hhalf, hhalf, ?_⟩
  simp only [P, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
  norm_num [X, Y]

/-! ### Three models in a cycle -/

/-- The laws of the three dice of the cycle. -/
noncomputable def diceLaw : Fin 3 → Measure ℝ :=
  ![(3 : ℝ≥0∞)⁻¹ • (Measure.dirac (2 / 9) + Measure.dirac (4 / 9) + Measure.dirac 1),
    (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 / 9) + Measure.dirac (6 / 9) + Measure.dirac (8 / 9)),
    (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (3 / 9) + Measure.dirac (5 / 9) + Measure.dirac (7 / 9))]

instance (i : Fin 3) : IsProbabilityMeasure (diceLaw i) := by
  constructor
  fin_cases i <;>
  · simp only [diceLaw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_apply,
      add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

-- Independent dice on a product space satisfy the hypotheses, so each beats the next one with
-- probability 5/9 although all three have the mean score 5/9, and no three numbers order them as
-- these probabilities do.
example :
    let P := Measure.pi diceLaw
    (∫ ω, ω 0 ∂P = 5 / 9 ∧ ∫ ω, ω 1 ∂P = 5 / 9 ∧ ∫ ω, ω 2 ∂P = 5 / 9) ∧
      P.real {ω | ω 1 < ω 0} = 5 / 9 ∧ P.real {ω | ω 2 < ω 1} = 5 / 9 ∧
      P.real {ω | ω 0 < ω 2} = 5 / 9 ∧
      ∀ sA sB sC : ℝ, ¬ ((1 / 2 < P.real {ω | ω 1 < ω 0} → sB < sA) ∧
        (1 / 2 < P.real {ω | ω 2 < ω 1} → sC < sB) ∧
        (1 / 2 < P.real {ω | ω 0 < ω 2} → sA < sC)) := by
  intro P
  have hlaw : ∀ i, HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (diceLaw i) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval diceLaw i).map_eq⟩
  have hind := iIndepFun_pi (μ := diceLaw) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := nontransitive_scores (hlaw 0) (hlaw 1) (hlaw 2)
    (hind.indepFun (by decide)) (hind.indepFun (by decide)) (hind.indepFun (by decide))
  exact ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩

/-! ### More questions -/

-- Independent questions, each like the example above with win rate 9/10 and mean difference
-- -1/100: with probability one the first model wins more questions than it loses and has the
-- smaller total score, for all large numbers of questions.
example :
    let ν := massLaw ![9 / 10, 1 / 10] (sum_two _ _ (by norm_num) (by norm_num) (by norm_num))
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let x : Fin 2 → ℝ := ![1 / 10, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ((range n).filter fun k ↦ x (ω k) < y (ω k)).card <
          ((range n).filter fun k ↦ y (ω k) < x (ω k)).card ∧
        ∑ k ∈ range n, x (ω k) < ∑ k ∈ range n, y (ω k) := by
  intro ν P x y
  have hp : ∀ i, 0 ≤ (![9 / 10, 1 / 10] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have heval : ∀ k, P.map (fun ω ↦ ω k) = ν := fun k ↦ Measure.infinitePi_map_eval _ k
  have hmeas : ∀ (f : Fin 2 → ℝ) (k : ℕ), Measurable fun ω : ℕ → Fin 2 ↦ f (ω k) :=
    fun f k ↦ (measurable_of_finite f).comp (measurable_pi_apply k)
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ i ↦ x i - y i)
    (fun _ ↦ measurable_of_finite _)
  have hident : ∀ k, IdentDistrib (fun ω ↦ x (ω k) - y (ω k)) (fun ω ↦ x (ω 0) - y (ω 0))
      P P := fun k ↦ by
    refine ⟨(hmeas (fun i ↦ x i - y i) k).aemeasurable,
      (hmeas (fun i ↦ x i - y i) 0).aemeasurable, ?_⟩
    have e : ∀ j, P.map (fun ω ↦ x (ω j) - y (ω j)) = ν.map (fun i ↦ x i - y i) := fun j ↦ by
      rw [← heval j, Measure.map_map (g := fun i ↦ x i - y i)
        (f := fun ω : ℕ → Fin 2 ↦ ω j) (measurable_of_finite _) (measurable_pi_apply j)]
      rfl
    rw [e k, e 0]
  have hint : Integrable (fun ω ↦ x (ω 0) - y (ω 0)) P :=
    Integrable.of_bound (hmeas (fun i ↦ x i - y i) 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rcases Fin.exists_fin_two.1 ⟨ω 0, rfl⟩ with h | h <;> norm_num [h, x, y])
  have hreal : ∀ S : Set (Fin 2), P.real {ω | ω 0 ∈ S} = ν.real S := fun S ↦ by
    rw [← heval 0, map_measureReal_apply (measurable_pi_apply 0) (Set.toFinite S).measurableSet]
    rfl
  have hw : P.real {ω | y (ω 0) < x (ω 0)} = 9 / 10 := by
    rw [show {ω : ℕ → Fin 2 | y (ω 0) < x (ω 0)} = {ω | ω 0 ∈ {i | y i < x i}} from rfl, hreal]
    simp only [ν, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [x, y]
  have hl : P.real {ω | x (ω 0) < y (ω 0)} = 1 / 10 := by
    rw [show {ω : ℕ → Fin 2 | x (ω 0) < y (ω 0)} = {ω | ω 0 ∈ {i | x i < y i}} from rfl, hreal]
    simp only [ν, massLaw_real _ hp, Fin.sum_univ_two, Set.indicator_apply, Set.mem_ofPred_eq]
    norm_num [x, y]
  have hmean : ∫ ω, x (ω 0) - y (ω 0) ∂P = -1 / 100 := by
    have e : ∫ ω, x (ω 0) - y (ω 0) ∂P = ∫ i, x i - y i ∂ν := by
      rw [← heval 0, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    rw [e, massLaw_integral _ hp, Fin.sum_univ_two]
    norm_num [x, y]
  obtain ⟨-, -, h⟩ := more_questions (P := P) (X := fun k ω ↦ x (ω k)) (Y := fun k ω ↦ y (ω k))
    (hmeas x) (hmeas y) (fun j k hjk ↦ hind.indepFun hjk) hident hint
  exact h (by rw [hw, hl]; norm_num) (by rw [hmean]; norm_num)

end MathlibExtTest.Probability.Statistics.WinRateAndMeanScore
