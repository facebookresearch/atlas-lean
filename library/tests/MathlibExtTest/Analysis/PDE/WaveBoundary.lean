/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.WaveBoundary
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Tactic.NormNum

/-!
# Tests for wave boundary types
-/

open WaveBoundary

variable {n : ℕ} (c : Set.Ioi (0 : ℝ))
  (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : ‖v‖ = 1)

-- A horizontal initial slice is spacelike and incoming at every positive speed.
example :
    let ν : Metric.sphere (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) 1 :=
      ⟨WithLp.toLp 2 (-1, 0), by simp⟩
    IsSpacelike c ν ∧ IsIncoming c ν ∧ ¬ IsOutgoing c ν := by
  norm_num [IsSpacelike, IsIncoming, IsOutgoing]

-- A stationary wall has zero time component and satisfies neither face condition.
example :
    let ν : Metric.sphere (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) 1 :=
      ⟨WithLp.toLp 2 (0, v), by simp [hv]⟩
    IsTimelike c ν ∧ ¬ IsIncoming c ν ∧ ¬ IsOutgoing c ν := by
  simp [IsTimelike, IsIncoming, IsOutgoing, hv, show 0 < c.val from c.property]

-- At speed 3/4 the two signs of the time component give opposite characteristic faces.
example :
    let speed : Set.Ioi (0 : ℝ) := ⟨3 / 4, by norm_num⟩
    let ν : Metric.sphere (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) 1 :=
      ⟨WithLp.toLp 2 (3 / 5, (4 / 5 : ℝ) • v), by
        norm_num [WithLp.prod_norm_eq_of_L2, norm_smul, hv, Real.norm_eq_abs]⟩
    IsCharacteristic speed ν ∧ IsOutgoing speed ν ∧ ¬ IsIncoming speed ν ∧
      IsCharacteristic speed (-ν) ∧ IsIncoming speed (-ν) ∧ ¬ IsOutgoing speed (-ν) := by
  norm_num [IsCharacteristic, IsOutgoing, IsIncoming, norm_smul, hv, Real.norm_eq_abs]
