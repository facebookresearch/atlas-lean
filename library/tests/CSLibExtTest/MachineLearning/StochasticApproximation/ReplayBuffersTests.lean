/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.ReplayBuffers
import Mathlib.Tactic.NormNum

/-!
# Tests for the uses of transitions by replay buffers

* A first-in-first-out buffer of capacity $4$ with one draw per step: a transition is used once
  on average, with variance $3/4$, and never with probability $81/256$.
* A reservoir of capacity $2$ after $4$ arrivals: a draw picks arrival $0$ with probability $1/4$,
  and arrival $0$ is in the reservoir with probability $1/2$.
* Capacity $2$ after $10$ arrivals: a draw comes from the first $5$ arrivals with probability
  $1/2$ from the reservoir and $0$ from the first-in-first-out buffer.
* Capacity $3$, two draws per step, arrival $2$ and steps up to $10$: the probabilities that the
  draws of the first-in-first-out buffer pick arrival $2$ add up to $2$, and those of the reservoir
  to $2 (1/3 + \dots + 1/10)$.

Every hypothesis of the examples is proved.
-/

open Finset Cslib.MachineLearning.StochasticApproximation.ReplayBuffers
open CSLibExt.MachineLearning.GeneralizationBounds (indexMeasure)
open MathlibExt.InformationTheory.LayeredInnerListConcatenation (agree)

example : (∫ a, (agree a (Fin.divNat (m := 4) (n := 1)) : ℝ) ∂indexMeasure 4 (4 * 1)) = 1 ∧
    ProbabilityTheory.variance (fun a => (agree a (Fin.divNat (m := 4) (n := 1)) : ℝ))
      (indexMeasure 4 (4 * 1)) = 3 / 4 ∧
    (indexMeasure 4 (4 * 1)).real {a | agree a (Fin.divNat (m := 4) (n := 1)) = 0} = 81 / 256 := by
  obtain ⟨h1, h2, h3⟩ := fifo_uses (B := 4) 1
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num⟩

example : (reservoirDraw 2 4 0).toReal = 1 / 4 := by
  rw [reservoirDraw_apply (by norm_num) (by norm_num)]
  norm_num

example : ∑' s, (Cslib.Algorithms.Lean.ReservoirSampling.positions 2 4 s).toReal *
    (if 0 ∈ s then 1 else 0) = 1 / 2 := by
  rw [reservoir_mem (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : ∑ j ∈ range 5, (reservoirDraw 2 10 j).toReal = 1 / 2 ∧
    ∑ j ∈ range 5, (fifoDraw 2 10 j).toReal = 0 := by
  obtain ⟨h1, h2⟩ := old_share (B := 2) (m := 10) (τ := 5) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

example : ∑ m ∈ Ioc 2 10, (2 : ℕ) * (fifoDraw 3 m 2).toReal = 2 ∧
    ∑ m ∈ Ioc 2 10, (2 : ℕ) * (reservoirDraw 3 m 2).toReal =
      2 * ∑ m ∈ Ioc (2 : ℕ) 10, (1 / (m : ℝ)) := by
  obtain ⟨h1, h2⟩ := expected_uses (B := 3) (by norm_num) 2 2 10
  refine ⟨by rw [h2 (by norm_num) (by norm_num)]; norm_num, by rw [h1]; norm_num⟩
