/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BlockExpertRegret
import Mathlib.Tactic

open Cslib.MachineLearning.OnlineExperts Convexity Finset MathlibExt.GameTheory.Regret

private noncomputable def chosen (t : ℕ) (h : Fin t → Bool → Set.Icc (0 : ℝ) 1) : Bool :=
  if ht : 0 < t then decide ((h ⟨0, ht⟩ true : ℝ) < 1 / 3) else true

private noncomputable def learner : Policy Bool := ofDeterministic chosen

-- Only the first physical round charges action true. An immediate decision reacts on round 1,
-- but a two-round policy holds its first decision and then reads the completed mean of 1/2.
private def firstCharge (t : ℕ) (a : Bool) : Set.Icc (0 : ℝ) 1 := if t = 0 ∧ a then 1 else 0

example : (blockMeans 2 firstCharge 0 true : ℝ) = 1 / 2 := by
  norm_num [blockMeans, blockAverage, Fin.sum_univ_succ, firstCharge]

example : (decision (blockPolicy 2 learner) firstCharge 1).weights true = 1 ∧
    (decision learner firstCharge 1).weights true = 0 ∧
    (decision (blockPolicy 2 learner) firstCharge 2).weights true = 0 := by
  norm_num [decision, blockPolicy, blockAverage, learner, ofDeterministic, chosen, firstCharge,
    Fin.sum_univ_succ, StdSimplex.single]

-- Both completed rounds are free. The last round charges only the chosen action, attaining the
-- entire one-round surcharge while the best fixed expert still pays zero.
private def tailLoss (t : ℕ) (a : Bool) : Set.Icc (0 : ℝ) 1 := if t = 2 ∧ a then 1 else 0
private noncomputable def always : Policy Bool := fun _ _ => StdSimplex.single true

example : expectedLoss
      (fun (t : Fin 3) x => (decision (blockPolicy 2 always) tailLoss t.val).weights x)
      (fun t x => (tailLoss t.val x : ℝ)) = 1 ∧ bestLoss tailLoss 3 = 0 := by
  constructor
  · norm_num [expectedLoss, decision, always, blockPolicy, Fin.sum_univ_succ, Fintype.sum_bool,
      StdSimplex.single, tailLoss]
  · apply le_antisymm
    · apply (inf'_le _ (mem_univ false)).trans
      norm_num [cumulativeLoss, Fin.sum_univ_succ, tailLoss]
    · apply le_inf'; intro i _; exact sum_nonneg fun j _ => (tailLoss j.val i).property.1

example (P : Policy Bool) (l : ℕ → Bool → Set.Icc (0 : ℝ) 1) :
    bestLoss l 0 = 3 * bestLoss (blockMeans 3 l) 0 := (block_regret_identity 3 P l 0).2.1
