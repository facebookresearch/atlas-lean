/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BatchTemporalDifference
import Mathlib.Tactic

/-!
# Tests for batch TD(0)

The states `0`, `1`, `2`, `3` are `A`, `B`, a terminal state and a state `D` that the batch never
visits. Eight episodes give nine transitions: one episode goes `A → B → end` with rewards `0`, six
go `B → end` with reward `1` and one goes `B → end` with reward `0`. With initial values `0` at
the terminal state and `5` at `D`, the value of the empirical process is `3/4` at `B`, `3γ/4` at
`A`, `0` at the terminal state and `5` at `D`, while the only return observed from `A` is `0`.
Batch TD(0) with step `1/8` converges to it from any initial values at `A` and `B`.
-/

open Filter Topology
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.BatchTemporalDifference

namespace CSLibExtTest.Algorithms.Lean.MDP.BatchTemporalDifference

-- The batch: states, next states and rewards of the nine transitions.
private def x : Fin 9 → Fin 4 := ![0, 1, 1, 1, 1, 1, 1, 1, 1]

private def y : Fin 9 → Fin 4 := ![1, 2, 2, 2, 2, 2, 2, 2, 2]

private noncomputable def r : Fin 9 → ℝ := ![0, 0, 1, 1, 1, 1, 1, 1, 0]

private theorem visits_x : visits x 0 = 1 ∧ visits x 1 = 8 ∧ visits x 2 = 0 ∧ visits x 3 = 0 := by
  decide

example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (a b : ℝ) :
    let V₀ : Fin 4 → ℝ := ![a, b, 0, 5]
    mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀) =
        ![3 * γ / 4, 3 / 4, 0, 5] ∧
      r 0 + γ * r 1 = 0 ∧
      Tendsto (fun k => (tdStep x r y γ (1 / 8))^[k] V₀) atTop (𝓝 ![3 * γ / 4, 3 / 4, 0, 5]) := by
  intro V₀
  obtain ⟨hv0, hv1, hv2, hv3⟩ := visits_x
  obtain ⟨hmean, hiff, -⟩ := eq_mrpValue_empirical_iff x r y hγ0 hγ1 V₀
  have hV : ![3 * γ / 4, 3 / 4, 0, 5] =
      mrpValue (empKernel x y) (empKernel_mem x y) hγ0 hγ1 (empReward x r γ V₀) := by
    refine (hiff _).1 ⟨fun s hs => ?_, fun s hs => ?_⟩
    · fin_cases s <;> simp_all [V₀]
    · rw [hmean _ s hs]
      fin_cases s
      · change _ = (∑ i with x i = 0, (r i + γ * ![3 * γ / 4, 3 / 4, 0, 5] (y i))) /
          (visits x 0 : ℝ)
        rw [hv0, Finset.sum_filter]
        simp [Fin.sum_univ_succ, x, y, r]
        ring
      · change _ = (∑ i with x i = 1, (r i + γ * ![3 * γ / 4, 3 / 4, 0, 5] (y i))) /
          (visits x 1 : ℝ)
        rw [hv1, Finset.sum_filter]
        simp [Fin.sum_univ_succ, x, y, r]
        norm_num
      · exact absurd hv2 hs
      · exact absurd hv3 hs
  refine ⟨hV.symm, by simp [r], ?_⟩
  have h := (norm_tdStep_iterate_sub_le x r y hγ0 hγ1 V₀ (α := 1 / 8) (by norm_num)).2.2
    (by norm_num) fun s => by
      fin_cases s <;> simp [hv0, hv1, hv2, hv3] <;> linarith
  rw [hV]
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.BatchTemporalDifference
