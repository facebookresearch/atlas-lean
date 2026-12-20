/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MoranImmigration

/-! Tests for the Moran model with immigration and selection: exact values of the transition
probabilities and of one- and two-step expectations on small populations, the source's one-step
moment formulas (Gackou, Guillin and Personne; equations (4.4) and (4.5) in Chapter 4 of Gackou's
thesis) checked on an example, instances of the stochasticity lemmas under the weak scaling
`s = s' / J`, `m = m' / J` (so their hypotheses can be met), and the reduction to the Moran
process of `Moran.lean` without immigration. -/

namespace DomainsTest.Biology.PopulationGenetics.MoranImmigration

open Domains.Biology.PopulationGenetics.MoranImmigration
open MathlibExt.Biology.PopulationGenetics.Moran (moranUp moranDown)

/-! ### Transition probabilities -/

/-- Neutral, without immigration: from frequency `1 / 2` the frequency goes up or down with
probability `1 / 4` each. -/
example (p : ℝ) : upProb 0 0 p (1 / 2) = 1 / 4 ∧ downProb 0 0 p (1 / 2) = 1 / 4 := by
  norm_num [upProb, downProb]

/-- Selection `s = 1` without immigration: a resident parent is of type 1 with probability
`(1 / 2) · 2 / (1 + 1 / 2) = 2 / 3`, so `P₊(1 / 2) = 1 / 3` and `P₋(1 / 2) = 1 / 6`. -/
example (p : ℝ) : upProb 1 0 p (1 / 2) = 1 / 3 ∧ downProb 1 0 p (1 / 2) = 1 / 6 := by
  norm_num [upProb, downProb]

/-- Only immigrants of type 1 (`m = 1`, `p = 1`): the frequency never goes down. -/
example (s x : ℝ) : upProb s 1 1 x = 1 - x ∧ downProb s 1 1 x = 0 := by
  simp [upProb, downProb]

/-- The stochasticity lemmas under the weak scaling, with `J = 4`, `s' = -3` (so `s = -3 / 4`),
`m' = 2` (so `m = 1 / 2`), `p = 1 / 3` and `x = 1 / 4`. -/
example : 0 ≤ upProb (-3 / 4) (2 / 4) (1 / 3) (1 / 4) ∧
    0 ≤ downProb (-3 / 4) (2 / 4) (1 / 3) (1 / 4) ∧
    upProb (-3 / 4) (2 / 4) (1 / 3) (1 / 4) + downProb (-3 / 4) (2 / 4) (1 / 3) (1 / 4) ≤ 1 :=
  ⟨upProb_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    downProb_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    upProb_add_downProb_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- At the boundary the chain cannot leave `[0, 1]`. -/
example (s m p : ℝ) : downProb s m p 0 = 0 ∧ upProb s m p 1 = 0 :=
  ⟨downProb_zero s m p, upProb_one s m p⟩

/-! ### One step -/

/-- Only immigrants of type 1, `J = 4`, from `1 / 2`: the frequency goes up by `1 / 4` with
probability `1 / 2`, so `E[X_1] = 5 / 8`. -/
example (s : ℝ) : step 4 s 1 1 id (1 / 2) = 5 / 8 := by
  norm_num [step, upProb, downProb]

/-- The mean change in one step, equation (4.4), at `J = 10`, `s = 1`, `m = 1 / 2`, `p = 1 / 2`,
`x = 1 / 2`: `(m (p - x) + (1 - m) s x (1 - x) / (1 + s x)) / J = 1 / 120`, which is also
`(P₊ - P₋) / J = (7 / 24 - 5 / 24) / 10` computed from the transition probabilities. -/
example : step 10 1 (1 / 2) (1 / 2) id (1 / 2) - 1 / 2 = 1 / 120 := by
  rw [step_id_sub 10 1 (1 / 2) (1 / 2) (by norm_num)]
  norm_num

example : step 10 1 (1 / 2) (1 / 2) id (1 / 2) - 1 / 2 = 1 / 120 := by
  norm_num [step, upProb, downProb]

/-- The second moment of the change in one step, equation (4.5), at the same parameters:
`(m p (1 - 2x) + (1 - m) (1 + s) x (1 - 2x) / (1 + s x) + x) / J² = 1 / 200`, which is also
`(P₊ + P₋) / J² = (7 / 24 + 5 / 24) / 100`. -/
example : step 10 1 (1 / 2) (1 / 2) (fun y => (y - 1 / 2) ^ 2) (1 / 2) = 1 / 200 := by
  rw [step_sub_sq]
  norm_num

example : step 10 1 (1 / 2) (1 / 2) (fun y => (y - 1 / 2) ^ 2) (1 / 2) = 1 / 200 := by
  norm_num [step, upProb, downProb]

/-! ### Several steps -/

/-- Only immigrants of type 1, `J = 2`, from `0`: the first step goes to `1 / 2` surely, the
second to `1` with probability `1 / 2`, so `E[X_2] = 3 / 4`. -/
example (s : ℝ) : expectation 2 s 1 1 2 id 0 = 3 / 4 := by
  norm_num [expectation, step, upProb, downProb]

/-- The neutral chain without immigration is a martingale: two steps from `1 / 2` with `J = 4`
keep the mean `1 / 2`. -/
example (p : ℝ) : expectation 4 0 0 p 2 id (1 / 2) = 1 / 2 := by
  norm_num [expectation, step, upProb, downProb]

/-- Expectations of constants. -/
example : expectation 5 (3 / 10) (1 / 10) (1 / 2) 7 (fun _ => 2) (2 / 5) = 2 :=
  expectation_const 5 _ _ _ 7 2 _

/-! ### Without immigration: the Moran process of `Moran.lean` -/

/-- With `m = 0`, `s = 1`, `N = 2` and one mutant, the transition probabilities are those of the
Moran process with mutant fitness `r = 2`. -/
example (p : ℝ) :
    upProb 1 0 p ((1 : ℕ) / (2 : ℕ)) = moranUp (1 + 1) 2 1 ∧
      downProb 1 0 p ((1 : ℕ) / (2 : ℕ)) = moranDown (1 + 1) 2 1 :=
  ⟨upProb_zero_eq_moranUp (by norm_num) p (by norm_num) (by norm_num),
    downProb_zero_eq_moranDown (by norm_num) p (by norm_num) (by norm_num)⟩

/-! ### The chain as a stochastic matrix -/

/-- The hypotheses of `transitionMatrix` can be met, and its two-step transition probabilities
give the expectation `E_0[X_2] = 3 / 4` computed above (`J = 2`, only immigrants of type 1). -/
example : ∑ j, (transitionMatrix (J := 2) (s := 0) (m := 1) (p := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).matPow 2 0 j *
        id ((j : ℝ) / ((2 : ℕ) : ℝ)) = 3 / 4 := by
  rw [sum_matPow_transitionMatrix_mul]
  norm_num [expectation, step, upProb, downProb]

/-- Its rows are probability vectors. -/
example (i : Fin 4) : ∑ j, (transitionMatrix (J := 3) (s := -1 / 2) (m := 1 / 3) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).prob i j
      = 1 :=
  StochasticMatrix.row_sum _ i

end DomainsTest.Biology.PopulationGenetics.MoranImmigration
