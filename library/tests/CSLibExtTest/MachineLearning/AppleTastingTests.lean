/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.AppleTasting
import CSLibExt.MachineLearning.OnlineClassification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for apple tasting

The example with $1000$ rounds assumes, for a general random learner, the measurability of its
numbers of mistakes; the example with a fair coin proves it for that learner, and every other
hypothesis of the theorems used is proved.

* The staged taster with $k = 2$ on $5$ rounds makes $2, 1, 0, 2, 1, 2$ mistakes for the switch
  rounds $0, \dots, 5$, and the one with $k = 3$ on $9$ rounds at most $3$.
* With $5$ rounds the deterministic value is $2$; with $1000$ rounds it is $44$.
* With no round there is no mistake; a learner that makes no mistake exists only for $T = 0$.
* With the label shown after every round, in the setting of `OnlineClassification`, the learner
  that says yes once it has seen a label $1$ makes at most one mistake on these labels.
* Every random learner with $1000$ rounds makes in expectation at least $27$ mistakes for some
  switch round; the hypotheses hold for a learner that tosses a fair coin between two staged
  tasters.
-/

open MeasureTheory Finset
open scoped ENNReal
open Cslib.MachineLearning.AppleTasting

namespace Cslib.MachineLearning.AppleTasting.Test

/-! ### The staged taster -/

example : mistakes (stagedTaster 2) (fun t => decide (0 ≤ t)) 5 = 2 := by decide
example : mistakes (stagedTaster 2) (fun t => decide (1 ≤ t)) 5 = 1 := by decide
example : mistakes (stagedTaster 2) (fun t => decide (2 ≤ t)) 5 = 0 := by decide
example : mistakes (stagedTaster 2) (fun t => decide (3 ≤ t)) 5 = 2 := by decide
example : mistakes (stagedTaster 2) (fun t => decide (4 ≤ t)) 5 = 1 := by decide
example : mistakes (stagedTaster 2) (fun t => decide (5 ≤ t)) 5 = 2 := by decide

example : ∀ s ≤ 9, mistakes (stagedTaster 3) (fun t => decide (s ≤ t)) 9 ≤ 3 :=
  (deterministic_value 9 3).1 (by norm_num)

/-! ### The deterministic value -/

-- With 5 rounds every learner can be forced to 2 mistakes, and some learner never makes 3.
example : (∀ L : List (Option Bool) → Bool, ∃ s ≤ 5, 2 ≤ mistakes L (fun t => decide (s ≤ t)) 5)
    ∧ ¬ ∀ L : List (Option Bool) → Bool, ∃ s ≤ 5, 3 ≤ mistakes L (fun t => decide (s ≤ t)) 5 :=
  ⟨(deterministic_value 5 2).2.2.2 (by norm_num), fun h =>
    absurd ((deterministic_value 5 3).2.2.1 h) (by norm_num)⟩

-- With 1000 rounds the deterministic value is 44.
example : (∀ L : List (Option Bool) → Bool,
      ∃ s ≤ 1000, 44 ≤ mistakes L (fun t => decide (s ≤ t)) 1000) ∧
    ∀ s ≤ 1000, mistakes (stagedTaster 44) (fun t => decide (s ≤ t)) 1000 ≤ 44 :=
  ⟨(deterministic_value 1000 44).2.2.2 (by norm_num), (deterministic_value 1000 44).1 (by norm_num)⟩

-- With no round there is no mistake.
example (L : List (Option Bool) → Bool) (y : ℕ → Bool) : mistakes L y 0 = 0 := by
  simp [mistakes]

-- A learner that makes no mistake for every switch round exists only when there is no round.
example (T : ℕ) :
    (∃ L : List (Option Bool) → Bool, ∀ s ≤ T, mistakes L (fun t => decide (s ≤ t)) T ≤ 0) ↔
      T = 0 := by
  rw [(deterministic_value T 0).2.1]
  omega

/-! ### Full feedback -/

-- The learner that says yes once it has seen a label 1, with the label shown after every round.
private def afterFirstOne (S : List (Unit × Bool)) (_ : Unit) : Bool := S.any (·.2)

-- The labels of the switch round `s`, as a list of examples of `OnlineClassification`.
private def switchLabels (s T : ℕ) : List (Unit × Bool) :=
  (List.range T).map fun t => ((), decide (s ≤ t))

-- After the first round, the labels of the switch round `s` are those of the switch round `s - 1`.
private lemma switchLabels_tail (s T : ℕ) :
    (List.map (fun t => ((), decide (s ≤ t))) (List.map Nat.succ (List.range T))) =
      switchLabels (s - 1) T := by
  rw [switchLabels, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  exact decide_eq_decide.2 (by omega)

-- On labels that are all 1, the learner that always says yes makes no mistake.
private lemma mistakes_yes (T : ℕ) :
    OnlineClassification.mistakes (fun _ _ => true) (switchLabels 0 T) = 0 := by
  induction T with
  | zero => simp [switchLabels]
  | succ T ih =>
    rw [switchLabels, List.range_succ_eq_map, List.map_cons, OnlineClassification.mistakes_cons,
      switchLabels_tail, Nat.zero_sub, ih]
    simp

-- With full feedback, one mistake is enough.
private lemma afterFirstOne_mistakes_le (T : ℕ) :
    ∀ s, OnlineClassification.mistakes afterFirstOne (switchLabels s T) ≤ 1 := by
  induction T with
  | zero => intro s; simp [switchLabels]
  | succ T ih =>
    intro s
    rw [switchLabels, List.range_succ_eq_map, List.map_cons, OnlineClassification.mistakes_cons,
      switchLabels_tail]
    rcases s with _ | s
    · have hL : (fun S => afterFirstOne (((), decide (0 ≤ 0)) :: S)) = fun _ _ => true := by
        funext S x; simp [afterFirstOne]
      rw [hL, Nat.zero_sub, mistakes_yes]
      simp [afterFirstOne]
    · have hL : (fun S => afterFirstOne (((), decide (s + 1 ≤ 0)) :: S)) = afterFirstOne := by
        funext S x; simp [afterFirstOne]
      rw [hL, Nat.add_sub_cancel]
      have := ih s
      simp only [afterFirstOne, List.any_nil] at this ⊢
      simp only [Nat.le_zero, Nat.add_one_ne_zero, decide_false, ↓reduceIte, zero_add]
      exact this

-- With the label shown after every round, the learner makes at most one mistake.
example (s T : ℕ) : OnlineClassification.mistakes afterFirstOne (switchLabels s T) ≤ 1 :=
  afterFirstOne_mistakes_le T s

/-! ### Random learners -/

-- Every random learner with 1000 rounds makes in expectation at least 27 mistakes for some
-- switch round.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → List (Option Bool) → Bool)
    (hL : ∀ s, Measurable fun ω => mistakes (L ω) (fun t => decide (s ≤ t)) 1000) :
    ∃ s ≤ 1000, 27 ≤ ∫ ω, (mistakes (L ω) (fun t => decide (s ≤ t)) 1000 : ℝ) ∂μ := by
  obtain ⟨s, hs, -, h⟩ := (random_mistakes_ge μ L 1000 hL).2
  refine ⟨s, hs, le_trans ?_ h⟩
  have : (447 / 10 : ℝ) ≤ √(2 * (1000 : ℕ)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  linarith

-- A fair coin on `Bool`.
private noncomputable def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

-- A learner that tosses a fair coin between the staged tasters with 1 and with 0 satisfies the
-- hypotheses; with 2 rounds some switch round costs it at least 1/4 mistakes in expectation.
example : ∃ s ≤ 2, (1 / 4 : ℝ) ≤ ∫ b, (mistakes (fun h => stagedTaster (if b then 1 else 0) h)
    (fun t => decide (s ≤ t)) 2 : ℝ) ∂fairCoin := by
  obtain ⟨s, hs, h, -⟩ := (random_mistakes_ge fairCoin
    (fun b h => stagedTaster (if b then 1 else 0) h) 2 fun _ => Measurable.of_discrete).2
  refine ⟨s, hs, le_trans (le_of_eq ?_) h⟩
  have : √((2 : ℕ) / 2 : ℝ) = 1 := by norm_num
  rw [this]
  norm_num

end Cslib.MachineLearning.AppleTasting.Test
