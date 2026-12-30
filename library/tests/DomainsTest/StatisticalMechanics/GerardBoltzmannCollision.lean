/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.StatisticalMechanics.GerardBoltzmannCollision

/-! # Boundary values of the entropy factor and the zero collision kernel -/

open StatisticalMechanics
open scoped NNReal ENNReal

example :
    let D := fun (a b : ℝ≥0) ↦
      (((a : ℝ≥0∞) : EReal) - ((b : ℝ≥0∞) : EReal)) * ENNReal.log ((a : ℝ≥0∞) / b)
    (∀ a b, 0 ≤ D a b) ∧ D 0 0 = 0 ∧ D 1 0 = ⊤ ∧ D 0 1 = ⊤ ∧ 0 * (D 1 0).toENNReal = 0 := by
  exact ⟨boltzmannEntropyFactor_nonneg, by simp, by simp, by simp, by simp⟩

local notation "V" => EuclideanSpace ℝ (Fin 1)

-- In dimension one a zero kernel gives a defined zero operator, even for a density with zeros.
example (f : ℝ≥0 → V → V → ℝ≥0) (t : ℝ≥0) (x v : V) (hf : Measurable (f t x)) :
    let (A, gain, loss, Q, e) := gerardBoltzmannCollision (fun _ ↦ 0) measurable_const
      (by intros; rfl) f t x hf
    A v = 0 ∧ gain v = 0 ∧ loss v = 0 ∧ Q = some 0 ∧ e v = 0 := by
  simp [gerardBoltzmannCollision, Pi.zero_def]
