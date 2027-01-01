/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.PluralityVote
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the error bounds of plurality votes

The votes `0, 1, 0, 2, 0` over three answers make `0` the strict plurality winner; the votes
`0, 1` tie, so neither answer wins, and an empty list of votes has no winner among two answers.
The bounds are instantiated for the coordinates of a product of copies of a law on three answers
and on two answers, which satisfy their independence and law hypotheses; with a uniform gap the
factor is `|α| - 1 = 2`, and for two answers with `p = 3/4` and `100` votes the bound is below
`1/10`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Concentration.PluralityVote

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.PluralityVote

/-! ### Strict plurality winners -/

-- The answer `0` gets three of the five votes and wins.
example : IsPluralityWinner (![0, 1, 0, 2, 0] : Fin 5 → Fin 3) 0 := by decide

-- The answer `1` does not win.
example : ¬ IsPluralityWinner (![0, 1, 0, 2, 0] : Fin 5 → Fin 3) 1 := by decide

-- A tie is not a win: with the votes `0, 1`, neither `0` nor `1` wins.
example : ¬ IsPluralityWinner (![0, 1] : Fin 2 → Fin 3) 0 ∧
    ¬ IsPluralityWinner (![0, 1] : Fin 2 → Fin 3) 1 := by decide

-- With no votes, no answer wins among two answers.
example : ¬ IsPluralityWinner (Fin.elim0 : Fin 0 → Bool) true := by decide

/-! ### The error bounds for product measures -/

-- The union bound for the coordinates of a product of copies of a law on three answers in
-- which `0` is a most likely answer.
example (n : ℕ) (ν : Measure (Fin 3)) [IsProbabilityMeasure ν]
    (hmode : ∀ a, a ≠ 0 → ν.real {a} ≤ ν.real {0}) :
    (Measure.pi fun _ : Fin n => ν).real {ω | ¬ IsPluralityWinner (fun i => ω i) 0} ≤
      ∑ a ∈ univ.erase 0, Real.exp (-(n * (ν.real {0} - ν.real {a}) ^ 2 / 2)) :=
  measureReal_not_isPluralityWinner_le (μ := Measure.pi fun _ : Fin n => ν)
    (X := fun i ω => ω i) (fun i => (measurePreserving_eval (fun _ => ν) i).hasLaw)
    (iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id) hmode

-- With a uniform gap `Δ` over three answers, the factor is `|α| - 1 = 2`.
example (n : ℕ) (ν : Measure (Fin 3)) [IsProbabilityMeasure ν] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hgap : ∀ a, a ≠ 0 → Δ ≤ ν.real {0} - ν.real {a}) :
    (Measure.pi fun _ : Fin n => ν).real {ω | ¬ IsPluralityWinner (fun i => ω i) 0} ≤
      2 * Real.exp (-(n * Δ ^ 2 / 2)) := by
  have h := measureReal_not_isPluralityWinner_le_mul (μ := Measure.pi fun _ : Fin n => ν)
    (X := fun i ω => ω i) (fun i => (measurePreserving_eval (fun _ => ν) i).hasLaw)
    (iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id) hΔ hgap
  rw [Fintype.card_fin] at h
  norm_num at h
  exact h

-- For two answers with `p = 3/4` and `100` votes, the probability that the votes for `true` are
-- at most the votes for `false` is at most `exp (-25/2)`, which is below `1/10`.
example (ν : Measure Bool) [IsProbabilityMeasure ν] (hp : ν.real {true} = 3 / 4) :
    (Measure.pi fun _ : Fin 100 => ν).real
        {ω | #{i | ω i = true} ≤ #{i | ω i = false}} ≤ 1 / 10 := by
  have h := measureReal_card_true_le_card_false_le (μ := Measure.pi fun _ : Fin 100 => ν)
    (X := fun i ω => ω i) (fun i => (measurePreserving_eval (fun _ => ν) i).hasLaw)
    (iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id) (by rw [hp]; norm_num)
  rw [hp] at h
  norm_num at h
  refine h.trans ?_
  have he : (1 : ℝ) + 25 / 2 ≤ Real.exp (25 / 2) := by
    linarith [Real.add_one_le_exp (25 / 2 : ℝ)]
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

end MathlibExtTest.Probability.Concentration.PluralityVote
