/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.PathwayMRF
import Mathlib.Tactic.NormNum

/-!
# Tests of the pathway Markov random field
-/

open Biology.StatisticalGenetics.PathwayMRF MathlibExt.Probability.Statistics.MultipleTesting

-- A single undirected edge contributes once, not once per orientation.
example : logOdds ⊤ (law (⊤ : SimpleGraph (Fin 2)) (fun _ => 2) 0 3 4 1)
    (fun _ => true) 0 = 8 := by
  have h := (pathwayConditionals (⊤ : SimpleGraph (Fin 2)) (fun _ => 2) 0 3 4).2.2.1
    (fun _ => 1) (by intros; norm_num)
  have hn : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  rw [h.2.2, hn]
  norm_num

-- An isolated gene has prior log odds h even when both interaction parameters are nonzero.
example (h : ℝ) (x : Fin 1 → Bool) :
    logOdds ⊥ (law (⊥ : SimpleGraph (Fin 1)) 0 h 3 4 1) x 0 = h := by
  have hs := (pathwayConditionals (⊥ : SimpleGraph (Fin 1)) 0 h 3 4).2.2.1
    (fun _ => 0) (by simp)
  simp [hs.2.2]

example {n : ℕ} (x : Fin n → Bool) (i : Fin n) : icmStep (fun _ => 1) x i = x := by
  simp [icmStep]

example : icmStep (fun x : Fin 1 → Bool => if x 0 then 2 else 1) (fun _ => false) 0 0 = true := by
  norm_num [icmStep]

example : bayesFDRCount (fun _ : Fin 1 => 1 / 2) 0 = 0 := by
  norm_num [bayesFDRCount, Nat.findGreatest, posteriorExpectedFDR, firstCalls, Finset.univ_unique]

example {n : ℕ} (p : (Fin n → Bool) → ℝ) (σ : Equiv.Perm (Fin n)) :
    expectedFDP p σ ∅ = 0 := by
  simp [expectedFDP]
