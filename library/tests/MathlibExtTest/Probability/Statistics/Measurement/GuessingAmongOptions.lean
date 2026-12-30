/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Measurement.GuessingAmongOptions
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.Statistics.GuessingAmongOptions

namespace MathlibExtTest.Probability.Statistics.GuessingAmongOptions

/-! ## A uniform law on the options -/

-- The uniform law on `Fin k` gives each option the probability `1 / k`.
theorem uniform_real (k : ℕ) [NeZero k] (j : Fin k) :
    (uniformOn (Set.univ : Set (Fin k))).real {x | x = j} = 1 / k := by
  rw [measureReal_def, uniformOn_univ, Set.ofPred_eq_eq_singleton, Measure.count_singleton,
    Fintype.card_fin, ENNReal.toReal_div]
  simp

/-! ## One question: knowledge with a Bernoulli law, guess with a uniform law -/

-- Knowledge and guess as the two coordinates of a product law.
noncomputable def oneQuestion (p : I) (k : ℕ) : Measure (Bool × Fin k) :=
  (bernoulliMeasure true false p).prod (uniformOn Set.univ)

theorem oneQuestion_indep (p : I) (k : ℕ) [NeZero k] :
    IndepFun (fun ω : Bool × Fin k ↦ ω.1) (fun ω ↦ ω.2) (oneQuestion p k) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

theorem oneQuestion_knows (p : I) (k : ℕ) [NeZero k] :
    (oneQuestion p k).real {ω | ω.1 = true} = p := by
  have h : {ω : Bool × Fin k | ω.1 = true} = Prod.fst ⁻¹' {true} := rfl
  rw [h, ← map_measureReal_apply measurable_fst (measurableSet_singleton _), oneQuestion,
    Measure.map_fst_prod, measure_univ, one_smul]
  simp

theorem oneQuestion_guess (p : I) (k : ℕ) [NeZero k] (j : Fin k) :
    (oneQuestion p k).real {ω | ω.2 = j} = 1 / k := by
  have h : {ω : Bool × Fin k | ω.2 = j} = Prod.snd ⁻¹' {x | x = j} := rfl
  rw [h, ← map_measureReal_apply (s := {x | x = j}) measurable_snd (measurableSet_singleton j),
    oneQuestion,
    Measure.map_snd_prod, measure_univ, one_smul, uniform_real]

-- The general statement on the product law.
theorem oneQuestion_spec (p : I) (k : ℕ) [NeZero k] (c : Fin k) (pen : ℝ) :
    (oneQuestion p k).real {ω | ω.1 = true ∨ ω.2 = c} = rightProb k p ∧
    (2 ≤ k → (p : ℝ) = (k * rightProb k p - 1) / (k - 1)) ∧
    ∫ ω, (if ω.1 = true ∨ ω.2 = c then (1 : ℝ) else -pen) ∂(oneQuestion p k) =
      p + (1 - p) * (1 - pen * (k - 1)) / k ∧
    (2 ≤ k → ∫ ω, (if ω.1 = true ∨ ω.2 = c then (1 : ℝ) else -(1 / (k - 1)))
      ∂(oneQuestion p k) = p) :=
  integral_score_of_guess measurable_fst measurable_snd (oneQuestion_indep p k)
    (oneQuestion_knows p k) (oneQuestion_guess p k) c pen

-- With $p = 0$ the model is right with probability $1/k$, here $1/3$.
example : (oneQuestion 0 3).real {ω | ω.1 = true ∨ ω.2 = 0} = 1 / 3 := by
  rw [(oneQuestion_spec 0 3 0 0).1, rightProb]
  norm_num

-- With $p = 1$ the model is right with probability one.
example : (oneQuestion 1 3).real {ω | ω.1 = true ∨ ω.2 = 0} = 1 := by
  rw [(oneQuestion_spec 1 3 0 0).1, rightProb]
  norm_num

-- With $k = 2$ and $p = 1/2$ the model is right with probability $3/4$, and with the penalty
-- $1/(k - 1) = 1$ its mean score is $p = 1/2$.
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

example : (oneQuestion half 2).real {ω | ω.1 = true ∨ ω.2 = 0} = 3 / 4 := by
  rw [(oneQuestion_spec half 2 0 0).1, rightProb]
  simp only [half]
  norm_num

example : ∫ ω, (if ω.1 = true ∨ ω.2 = 0 then (1 : ℝ) else -(1 / ((2 : ℕ) - 1)))
    ∂(oneQuestion half 2) = 1 / 2 :=
  (oneQuestion_spec half 2 0 0).2.2.2 le_rfl

-- Without a penalty, the mean score of the same model is its probability $3/4$ of being right.
example : ∫ ω, (if ω.1 = true ∨ ω.2 = 0 then (1 : ℝ) else -0) ∂(oneQuestion half 2) = 3 / 4 := by
  rw [(oneQuestion_spec half 2 0 0).2.2.1]
  simp only [half]
  norm_num

-- The correction recovers $p$ from the probability of a right answer.
example : (half : ℝ) = ((4 : ℕ) * rightProb 4 half - 1) / ((4 : ℕ) - 1) :=
  (oneQuestion_spec half 4 0 0).2.1 (by norm_num)

/-! ## Several questions with $k = 4$ and $p = 1/2$ -/

-- Right with probability $5/8 = 1/2 + (1 - 1/2)/4$.
noncomputable def fiveEighths : I := ⟨5 / 8, by norm_num, by norm_num⟩

-- Independent answers, right with probability $5/8$.
noncomputable def answers (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false fiveEighths

-- The indicator of a right answer to question $i$.
noncomputable def right {n : ℕ} (i : Fin n) (ω : Fin n → Bool) : ℝ := if ω i then 1 else 0

theorem right_measurable {n : ℕ} (i : Fin n) : Measurable (right i) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply i)

theorem right_iIndepFun (n : ℕ) : iIndepFun (fun i : Fin n ↦ right i) (answers n) :=
  iIndepFun_pi (X := fun _ (b : Bool) ↦ if b = true then (1 : ℝ) else 0)
    fun _ ↦ Measurable.of_discrete.aemeasurable

theorem right_val {n : ℕ} (i : Fin n) (ω : Fin n → Bool) : right i ω = 0 ∨ right i ω = 1 := by
  unfold right
  split_ifs <;> simp

theorem right_prob {n : ℕ} (i : Fin n) :
    (answers n).real {ω | right i ω = 1} = 5 / 8 := by
  have h : {ω : Fin n → Bool | right i ω = 1} = (fun ω ↦ ω i) ⁻¹' {true} := by
    ext ω
    simp [right]
  rw [h, ← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton _), answers,
    (measurePreserving_eval (fun _ ↦ bernoulliMeasure true false fiveEighths) i).map_eq]
  simp [fiveEighths]

theorem rightProb_k4_half : (5 / 8 : ℝ) = rightProb 4 (1 / 2) := by
  rw [rightProb]
  norm_num

-- With $n = 10$ questions: the corrected estimate has mean $1/2$ and variance
-- $(1 - 1/2)(1/2 + 1/3)/10 = 1/24$.
example : ∫ ω, ((4 : ℕ) * ((∑ i, right i ω) / (10 : ℕ)) - 1) / ((4 : ℕ) - 1) ∂(answers 10) =
      1 / 2 ∧
    variance (fun ω ↦ ((4 : ℕ) * ((∑ i, right i ω) / (10 : ℕ)) - 1) / ((4 : ℕ) - 1))
      (answers 10) = 1 / 24 := by
  have h := (corrected_estimate (by norm_num) right_measurable (right_iIndepFun 10) right_val
    right_prob).2 4 (1 / 2) (by norm_num) rightProb_k4_half
  refine ⟨h.1, ?_⟩
  rw [h.2.2]
  norm_num

-- The share of right answers to $10$ questions has variance $(5/8)(3/8)/10 = 3/128$.
example : variance (fun ω ↦ (∑ i, right i ω) / (10 : ℕ)) (answers 10) = 3 / 128 := by
  rw [(corrected_estimate (by norm_num) right_measurable (right_iIndepFun 10) right_val
    right_prob).1.2]
  norm_num

/-! ## What guessing costs -/

-- $k = 4$, $p = 1/2$: the variance ratio is $1 + 1/(3/2) = 5/3$, and $n$ questions are worth
-- $3n/5$ open ones, in the sense of the variance.
example (n : ℝ) : n * (1 / 2) / (1 / 2 + 1 / ((4 : ℕ) - 1)) = 3 / 5 * n := by
  norm_num
  ring

example (n : ℝ) (hn : 0 < n) :
    (1 - 1 / 2) * (1 / 2 + 1 / ((4 : ℕ) - 1)) / n = 5 / 3 * ((1 / 2) * (1 - 1 / 2) / n) := by
  rw [(guessing_cost 4 n (1 / 2)).1 (by norm_num) hn (by norm_num)]
  norm_num

-- In the sense of the variance, $k = 4$ and $p = 1/3$: worth one half; $k = 2$ and $p = 1/2$:
-- worth one third.
example (n : ℝ) : n * (1 / 3) / (1 / 3 + 1 / ((4 : ℕ) - 1)) = 1 / 2 * n := by
  norm_num
  ring

example (n : ℝ) : n * (1 / 2) / (1 / 2 + 1 / ((2 : ℕ) - 1)) = 1 / 3 * n := by
  norm_num
  ring

example (n : ℝ) (hn : 0 < n) : n * (1 / 2) / (1 / 2 + 1 / ((2 : ℕ) - 1)) < n :=
  (guessing_cost 2 n (1 / 2)).2.2.1 le_rfl hn (by norm_num)

-- At $p = 0$ the expression $np/(p + 1/(k - 1))$ has the algebraic value $0$; it is read as a
-- number of open questions, in the sense of the variance, only for $0 < p < 1$.
example (n : ℝ) : n * 0 / (0 + 1 / ((4 : ℕ) - 1)) = 0 := by
  simp

-- Two models with $p_1 = 1/2$ and $p_2 = 0$ and $k = 4$ options: the gap $1/2$ shrinks to
-- $3/8$.
example : rightProb 4 (1 / 2) - rightProb 4 0 = 3 / 8 := by
  rw [(guessing_cost 4 1 0).2.2.2.1]
  norm_num

/-! ## A penalty for wrong answers -/

-- The uniform law on the options left, as the identity on `Fin r`.
theorem optionsLeft_spec (r : ℕ) [NeZero r] (c : Fin r) (pen : ℝ) :
    ∫ x, (if x = c then (1 : ℝ) else -pen) ∂(uniformOn (Set.univ : Set (Fin r))) =
      (1 - pen * (r - 1)) / r ∧
    ∀ k : ℕ, 2 ≤ k → r ≤ k →
      ∫ x, (if x = c then (1 : ℝ) else -(1 / (k - 1))) ∂(uniformOn (Set.univ : Set (Fin r))) =
        (k - r) / (r * (k - 1)) ∧
      (∫ x, (if x = c then (1 : ℝ) else -(1 / (k - 1)))
        ∂(uniformOn (Set.univ : Set (Fin r))) = 0 ↔ r = k) ∧
      (r < k → 0 < ∫ x, (if x = c then (1 : ℝ) else -(1 / (k - 1)))
        ∂(uniformOn (Set.univ : Set (Fin r)))) :=
  integral_penalty_score (P := uniformOn (Set.univ : Set (Fin r))) measurable_id
    (uniform_real r) c pen

-- $r = 1$: the only option left is right, mean score $1$.
example : ∫ x, (if x = (0 : Fin 1) then (1 : ℝ) else -(1 / ((4 : ℕ) - 1)))
    ∂(uniformOn (Set.univ : Set (Fin 1))) = 1 := by
  rw [((optionsLeft_spec 1 0 0).2 4 (by norm_num) (by norm_num)).1]
  norm_num

-- $r = k = 4$: on average a blind guess scores $0$.
example : ∫ x, (if x = (0 : Fin 4) then (1 : ℝ) else -(1 / ((4 : ℕ) - 1)))
    ∂(uniformOn (Set.univ : Set (Fin 4))) = 0 :=
  ((optionsLeft_spec 4 0 0).2 4 (by norm_num) le_rfl).2.1.2 rfl

-- $r = 2$ out of $k = 4$: mean score $(4 - 2)/(2 \cdot 3) = 1/3$.
example : ∫ x, (if x = (0 : Fin 2) then (1 : ℝ) else -(1 / ((4 : ℕ) - 1)))
    ∂(uniformOn (Set.univ : Set (Fin 2))) = 1 / 3 := by
  rw [((optionsLeft_spec 2 0 0).2 4 (by norm_num) (by norm_num)).1]
  norm_num

-- Without a penalty a blind guess among $4$ options scores $1/4$ on average.
example : ∫ x, (if x = (0 : Fin 4) then (1 : ℝ) else -0)
    ∂(uniformOn (Set.univ : Set (Fin 4))) = 1 / 4 := by
  rw [(optionsLeft_spec 4 0 0).1]
  norm_num

end MathlibExtTest.Probability.Statistics.GuessingAmongOptions
