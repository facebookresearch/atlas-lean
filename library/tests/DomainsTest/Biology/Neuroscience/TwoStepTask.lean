/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.TwoStepTask
import Mathlib.Tactic.NormNum

/-!
# Tests for hybrid model-based and model-free control in the two-step task

* **One trial.** From values `Q` with `Q(s_A, a_A) = 0` and `Q(s_B, a_A) = 1`, a trial choosing
  `a_A`, reaching `s_B`, choosing `a_A` and receiving `r₂ = 3`, at `α = 1/2` and `λ = 1/2`, has
  the errors `δ₁ = 1` and `δ₂ = 2`, and ends with `Q(s_A, a_A) = 1/2 + 1/2 = 1` and
  `Q(s_B, a_A) = 2`, computed from the definition and from the closed form. With `λ = 0` the
  first-stage value moves by `α δ₁ = 1/2` only; with `λ = 1` by `α (r₂ - Q(s_A, a_A)) = 3/2`.
* **Model-based values.** With transitions `0.7` (common) and `0.3` (rare) from `a_A`, and
  second-stage values `(0.4, 0.6)` in `s_B` and `(0.5, 0.2)` in `s_C`,
  `Q_MB(s_A, a_A) = 0.7 · 0.6 + 0.3 · 0.5 = 0.57`.
* **The weight.** `w = 0` gives the model-free values, `w = 1` the model-based ones, and the
  second stage always uses the model-free values.
* **Choice.** At `β = 0` both actions have probability `1/2`. As `β → ∞`, in `s_B`, where the two
  actions tie, both probabilities tend to `1/2`; in `s_C`, where `a_A` has the larger value, its
  probability tends to `1` and that of `a_B` to `0`.
-/

open Filter Topology
open Cslib.MachineLearning.SarsaLambda Cslib.Algorithms.Lean.MarkovDecision
open Domains.Biology.Neuroscience.TwoStepTask

namespace DomainsTest.Biology.Neuroscience.TwoStepTask

private theorem sum_twoStepAction (f : TwoStepAction → ℝ) : ∑ a, f a = f .aA + f .aB := by
  rw [show (Finset.univ : Finset TwoStepAction) = {.aA, .aB} from rfl]
  exact Finset.sum_pair (by decide)

private theorem qMax_twoStep (Q : TwoStepState × TwoStepAction → ℝ) (s : TwoStepState) :
    qMax Q s = max (Q (s, .aA)) (Q (s, .aB)) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun b _ => by cases b <;> simp
  · exact max_le (Finset.le_sup' (fun b => Q (s, b)) (Finset.mem_univ _))
      (Finset.le_sup' (fun b => Q (s, b)) (Finset.mem_univ _))

/-! ### One trial -/

-- `Q(s_B, a_A) = 1` and every other value `0`.
private noncomputable def q₀ : TwoStepState × TwoStepAction → ℝ :=
  fun p => if p = (.sB, .aA) then 1 else 0

/-- The errors of the trial are `δ₁ = Q(s_B, a_A) - Q(s_A, a_A) = 1` and
`δ₂ = r₂ - Q(s_B, a_A) = 2`. -/
example : sarsaLambdaErrors (1 / 2) (1 / 2) [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ 0 = [1, 2] := by
  rw [sarsaLambdaErrors_twoStep _ _ _ (by decide)]
  norm_num [q₀]

/-- The trial from the definition: `Q(s_A, a_A) = 1`, `Q(s_B, a_A) = 2`, `Q(s_C, a_B) = 0`. -/
example : sarsaLambdaTrial (1 / 2) (1 / 2) [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sA, .aA) = 1 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sB, .aA) = 2 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sC, .aB) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [sarsaLambdaTrial, sarsaLambdaEpisode, sarsaLambdaNext, Function.update_apply, q₀]

/-- The closed form gives the same values. -/
example : sarsaLambdaTrial (1 / 2) (1 / 2) [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sA, .aA) = 1 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sB, .aA) = 2 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sC, .aB) = 0 := by
  rw [sarsaLambdaTrial_twoStep _ _ _ (by decide)]
  norm_num [q₀]

/-- With `λ = 0` the first-stage value moves by `α δ₁ = 1/2` only. -/
example : sarsaLambdaTrial (1 / 2) 0 [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sA, .aA) = 1 / 2 := by
  rw [sarsaLambdaTrial_twoStep _ _ _ (by decide)]
  norm_num [q₀]

/-- With `λ = 1` the first-stage value moves by `α (r₂ - Q(s_A, a_A)) = 3/2`. -/
example : sarsaLambdaTrial (1 / 2) 1 [(.sA, .aA, 0), (.sB, .aA, 3)] q₀ (.sA, .aA) = 3 / 2 := by
  rw [sarsaLambdaTrial_twoStep _ _ _ (by decide)]
  norm_num [q₀]

/-! ### Model-based values and the weight -/

-- Common transition `0.7` to `s_B` and rare transition `0.3` to `s_C` under `a_A`, the reverse
-- under `a_B`.
private noncomputable def trans : TwoStepAction → TwoStepState → ℝ
  | .aA, .sB => 7 / 10
  | .aA, .sC => 3 / 10
  | .aB, .sB => 3 / 10
  | .aB, .sC => 7 / 10
  | _, .sA => 0

-- Second-stage values `(0.4, 0.6)` in `s_B` and `(0.5, 0.2)` in `s_C`, and `0` in `s_A`.
private noncomputable def q₁ : TwoStepState × TwoStepAction → ℝ
  | (.sB, .aA) => 2 / 5
  | (.sB, .aB) => 3 / 5
  | (.sC, .aA) => 1 / 2
  | (.sC, .aB) => 1 / 5
  | (.sA, _) => 0

/-- `Q_MB(s_A, a_A) = 0.7 · 0.6 + 0.3 · 0.5 = 0.57`. -/
example : twoStepModelBasedValue trans q₁ .aA = 57 / 100 := by
  rw [twoStepModelBasedValue, qMax_twoStep, qMax_twoStep]
  norm_num [trans, q₁]

/-- The model-based value is the Bellman backup in the task's Markov decision process. -/
example : qBellman (twoStepMDP trans) 1 q₁ (.sA, .aA) = 57 / 100 := by
  rw [← twoStepModelBasedValue_eq_qBellman, twoStepModelBasedValue, qMax_twoStep, qMax_twoStep]
  norm_num [trans, q₁]

/-- The weight `w = 0` gives the model-free value, `w = 1` the model-based value, and the second
stage uses the model-free values. -/
example : twoStepNetValue 0 trans q₁ (.sA, .aA) = q₁ (.sA, .aA) ∧
    twoStepNetValue 1 trans q₁ (.sA, .aA) = twoStepModelBasedValue trans q₁ .aA ∧
    twoStepNetValue (1 / 2) trans q₁ (.sB, .aB) = q₁ (.sB, .aB) := by
  refine ⟨?_, ?_, rfl⟩ <;> simp [twoStepNetValue]

/-! ### Choice -/

/-- At `β = 0` both actions have probability `1/2`. -/
example : twoStepChoiceProb 0 (1 / 2) trans q₁ .sA .aA = 1 / 2 := by
  rw [twoStepChoiceProb, Real.softmax, sum_twoStepAction]
  norm_num

-- Second-stage values that tie in `s_B` and favour `a_A` in `s_C`.
private noncomputable def q₂ : TwoStepState × TwoStepAction → ℝ
  | (.sB, _) => 1
  | (.sC, .aA) => 2
  | (.sC, .aB) => 0
  | (.sA, _) => 0

/-- With a tie in `s_B`, the probability of `a_A` tends to `1/2` as `β → ∞`. -/
example : Tendsto (fun β => twoStepChoiceProb β (1 / 2) trans q₂ .sB .aA) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_twoStepChoiceProb_atTop (1 / 2) trans q₂ .sB .aA
  have hmax : ∀ b, twoStepNetValue (1 / 2) trans q₂ (.sB, b) ≤
      twoStepNetValue (1 / 2) trans q₂ (.sB, .aA) := fun b => by
    cases b <;> simp [twoStepNetValue, q₂]
  have hfilter : (Finset.univ.filter fun c => ∀ b, twoStepNetValue (1 / 2) trans q₂ (.sB, b) ≤
      twoStepNetValue (1 / 2) trans q₂ (.sB, c)) = {.aA, .aB} := by
    ext c
    cases c <;> simp [twoStepNetValue, q₂]
  rw [ite_eq_left hmax, Finset.filter_congr_decidable, hfilter,
    Finset.card_pair (by decide)] at h
  norm_num at h
  exact h

/-- In `s_C`, where `a_A` has the larger value, its probability tends to `1` and that of `a_B`
to `0` as `β → ∞`. -/
example : Tendsto (fun β => twoStepChoiceProb β (1 / 2) trans q₂ .sC .aA) atTop (𝓝 1) ∧
    Tendsto (fun β => twoStepChoiceProb β (1 / 2) trans q₂ .sC .aB) atTop (𝓝 0) := by
  constructor
  · have h := tendsto_twoStepChoiceProb_atTop (1 / 2) trans q₂ .sC .aA
    have hmax : ∀ b, twoStepNetValue (1 / 2) trans q₂ (.sC, b) ≤
        twoStepNetValue (1 / 2) trans q₂ (.sC, .aA) := fun b => by
      cases b <;> norm_num [twoStepNetValue, q₂]
    have hfilter : (Finset.univ.filter fun c => ∀ b, twoStepNetValue (1 / 2) trans q₂ (.sC, b) ≤
        twoStepNetValue (1 / 2) trans q₂ (.sC, c)) = {.aA} := by
      ext c
      cases c
      · simpa using hmax
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          reduceCtorEq, iff_false, not_forall, not_le]
        exact ⟨.aA, by norm_num [twoStepNetValue, q₂]⟩
    rw [ite_eq_left hmax, Finset.filter_congr_decidable, hfilter, Finset.card_singleton] at h
    norm_num at h
    exact h
  · have h := tendsto_twoStepChoiceProb_atTop (1 / 2) trans q₂ .sC .aB
    have hnot : ¬ ∀ b, twoStepNetValue (1 / 2) trans q₂ (.sC, b) ≤
        twoStepNetValue (1 / 2) trans q₂ (.sC, .aB) := fun hall => by
      have := hall .aA
      norm_num [twoStepNetValue, q₂] at this
    rwa [ite_eq_right hnot] at h

/-- As `β → 0` every choice probability tends to `1/2`. -/
example : Tendsto (fun β => twoStepChoiceProb β (1 / 2) trans q₂ .sC .aA) (𝓝 0) (𝓝 (1 / 2)) :=
  tendsto_twoStepChoiceProb_nhds_zero _ _ _ _ _

end DomainsTest.Biology.Neuroscience.TwoStepTask
