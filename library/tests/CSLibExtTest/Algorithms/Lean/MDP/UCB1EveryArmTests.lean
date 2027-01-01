/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.UCB1EveryArm
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.UCB1.Tests

open Cslib.MachineLearning.UCB1
open Filter

variable {K : ℕ} {x : Fin K → ℕ → ℝ} {A : ℕ → Fin K}

example (hA : IsUCB1Run x A) (hx : ∀ j n, x j n ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin K) {m t : ℕ}
    (ht : K + ⌈Real.exp (2 * m)⌉₊ + K * (4 * m + 1) < t) :
    m < Nat.count (A · = a) t :=
  (count_gt_and_tendsto_count hA hx a).1 ht

example [NeZero K] (hx : ∀ j n, x j n ∈ Set.Icc (0 : ℝ) 1) (a : Fin K) :
    Tendsto (fun t ↦ Nat.count (ucb1Arm x · = a) t) atTop atTop :=
  (count_gt_and_tendsto_count (isUCB1Run_ucb1Arm x) hx a).2

example (x : Fin 2 → ℕ → ℝ) (hx : ∀ j n, x j n ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin 2) {t : ℕ} (ht : 20 < t) : 1 < Nat.count (ucb1Arm x · = a) t := by
  have hexp : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hceil : ⌈Real.exp 2⌉₊ ≤ 8 := Nat.ceil_le.mpr hexp.le
  have hceil' : ⌈Real.exp (2 * ((1 : ℕ) : ℝ))⌉₊ ≤ 8 := by simpa using hceil
  exact (count_gt_and_tendsto_count (isUCB1Run_ucb1Arm x) hx a).1 (by
    omega)

end Cslib.Algorithms.Lean.MarkovDecision.UCB1.Tests
