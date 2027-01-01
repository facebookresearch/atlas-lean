/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SwitchedReplicatorMarkov

open Domains.Biology.Dynamics.SwitchedReplicatorMutator Set MeasureTheory
open scoped NNReal ENNReal

-- The stopped history at zero is the constant path with the initial observation.
example (i : Fin 2) (t : ℝ≥0) (A : Set (ℝ≥0 → ℝ × Fin 2)) (ha : MeasurableSet A)
    (D : Set (ℝ × Fin 2)) (hd : MeasurableSet D) :
    let P := switchingMeasure 1 1
    let Y := fun (y : ℝ × Fin 2) ω (u : ℝ) =>
      (switchedPath 0 0 0 1 1 1 y.1 y.2 ω u, regime 1 1 y.2 ω u)
    let H := {ω | (fun _ : ℝ≥0 => Y (0, i) ω 0) ∈ A}
    P {ω | ω ∈ H ∧ Y (0, i) ω t ∈ D} = ∫⁻ ω in H, P {η | Y (Y (0, i) ω 0) η t ∈ D} ∂P := by
  simpa using history_markov (b₁ := 0) (b₂ := 0) (μ₁ := 0) (μ₂ := 1) (x := 0)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one zero_lt_one
    ⟨le_rfl, zero_le_one⟩ i 0 t A ha D hd
