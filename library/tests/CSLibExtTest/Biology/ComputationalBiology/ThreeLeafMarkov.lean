/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Biology.ComputationalBiology.ThreeLeafMarkov
import Mathlib.Tactic.NormNum

/-! # Three-leaf Markov model: diagonal, independent and partially independent laws -/

open Cslib.Biology.ThreeLeafMarkov
open WantedExt.Biology.ComputationalBiology.GeneralMarkovFlatteningWanted
open Matrix

-- Identity transitions copy the root to all leaves, with no zero marginal entry.
example : Nonsingular ((fun _ : Fin 2 => 1 / 2), fun _ => 1) := by
  unfold Cslib.Biology.ThreeLeafMarkov.Nonsingular
  norm_num [Matrix.one_apply, Fin.forall_fin_two]

example : cayleyDelta (fun x => if x 0 = x 1 ∧ x 1 = x 2 then 1 / 2 else 0) = 1 / 16 := by
  norm_num [cayleyDelta]

-- Independent fair coins are strictly positive even though the parameters are singular.
example : ((fun _ : Fin 2 => 1 / 2), fun _ => Matrix.of fun _ _ => 1 / 2) ∈
    realizations true (fun _ => 1 / 8) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro a b h
    cases b with
    | none => simp [IsAwayFrom] at h
    | some e => norm_num
  · funext u
    rw [leafDist_star]
    norm_num
  · norm_num

example : ¬ Nonsingular ((fun _ : Fin 2 => 1 / 2), fun _ => Matrix.of fun _ _ => 1 / 2) := by
  intro h
  exact (h.2 0).1 (by norm_num [det_fin_two])

example : ¬ MarginalTests false (fun _ : Fin 3 → Fin 2 => 1 / 8) := by
  intro h
  exact h.1 (by norm_num [det_fin_two])

-- Leaves one and two agree, while the third is independent. Only one split is needed.
example : ∃ e : Fin 3,
    let F := flatten {e} (fun x : Fin 3 → Fin 2 => if x 0 = x 1 then (1 : ℝ) / 4 else 0)
    ∀ u v s t, F u s * F v t - F u t * F v s = 0 := by
  use 2
  simp [flatten]
  intro s t
  split_ifs <;> simp

example : cayleyDelta (fun x => if x 0 = x 1 then 1 / 4 else 0) = 0 := by
  norm_num [cayleyDelta]
