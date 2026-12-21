/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.CompoundCueLearning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the Rescorla–Wagner update of a compound cue

With two cues, the first present and the second absent, the absent cue keeps its strength
whatever the outcome. With salience `1/2` and learning rate `1/2`, so that `α β = 1/4`, two
present cues of strengths `(0, 0)` and an outcome of magnitude `1` move to `(1/4, 1/4)`, and
strengths `(1, 0)` stay: the trained first cue blocks the second. With three cues of strengths
`(1/2, 1/4, 1/4)`, all present, the outcome `1` is fully predicted, and no strength changes.
-/

namespace DomainsTest.Biology.Neuroscience.CompoundCueLearning

open WantedExt.Biology.CompoundCueLearningWanted

-- An absent cue keeps its strength, here with strengths `(3, -2)` and outcome `5`.
example : simultaneousUpdate (![1, 0] : Fin 2 → ℝ) ![3, -2] ![1 / 2, 1 / 2] (1 / 2) 5 1 = -2 :=
  (rescorlaWagner_update_properties ![1, 0] ![3, -2] ![1 / 2, 1 / 2] (1 / 2) 5
    (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> norm_num)
    (by norm_num)).1 1 rfl

-- The worked two-cue example, with salience `1/2` and learning rate `1/2`.
example :
    simultaneousUpdate (fun _ => 1) (fun _ => 0) (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2) 1 =
        (fun _ => 1 / 4) ∧
      simultaneousUpdate (fun _ => 1) (fun i : Fin 2 => if i = 0 then 1 else 0)
          (fun _ => (1 / 2 : ℝ)) (1 / 2) 1 = (fun i => if i = 0 then 1 else 0) :=
  (rescorlaWagner_update_properties ![1, 0] ![0, 0] ![0, 0] 0 0
    (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> norm_num)
    (by norm_num)).2.2 _ _ (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num)

-- A fully predicted outcome changes no strength.
example :
    simultaneousUpdate (fun _ : Fin 3 => (1 : ℝ)) ![1 / 2, 1 / 4, 1 / 4] (fun _ => 1 / 2)
        (1 / 2) 1 = ![1 / 2, 1 / 4, 1 / 4] := by
  refine (rescorlaWagner_update_properties (fun _ : Fin 3 => (1 : ℝ)) ![1 / 2, 1 / 4, 1 / 4]
    (fun _ => 1 / 2) (1 / 2) 1 (fun _ => Or.inr rfl) (fun _ => by norm_num)
    (by norm_num)).2.1 ?_
  simp [predictionError, Fin.sum_univ_three]
  norm_num

end DomainsTest.Biology.Neuroscience.CompoundCueLearning
