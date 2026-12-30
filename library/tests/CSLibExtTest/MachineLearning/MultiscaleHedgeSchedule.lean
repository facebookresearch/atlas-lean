/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MultiscaleHedgeSchedule

/-! # Tests for the multi-scale Hedge schedule -/

open Cslib.MachineLearning.MultiscaleHedge MathlibExt.GameTheory.Regret

-- Every run, including the last, has a first day with no completed meta-days.
example {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (k : Fin (numThreads ε)) (r : Fin (numRuns n ε k)) :
    ∃ t : Fin (horizon n ε), runOf n ε k t = r.val ∧ metaDone n ε k t = 0 ∧
      t.val = r.val * runLength n ε k := by
  obtain ⟨_, _, _, e, he⟩ := schedule_partition hn hε k
  have h := blockSize_pos hn ε
  obtain ⟨t, ht⟩ := e.surjective (r, ⟨0, h⟩, ⟨0, pow_pos h _⟩)
  obtain ⟨hr, hj, hd⟩ := he t
  rw [ht] at hr hj hd
  refine ⟨t, hr.symm, hj.symm, ?_⟩
  calc
    _ = runOf n ε k t * runLength n ε k + (metaDone n ε k t * metaLength n ε k +
        t.val % runLength n ε k % metaLength n ε k) := by
      simp only [runOf, metaDone, Nat.div_add_mod']
    _ = _ := by rw [← hr, ← hj, ← hd]; simp

example : swapRegret (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun t _ => t.val) = 0 :=
  swapRegret_fin_one _ _
