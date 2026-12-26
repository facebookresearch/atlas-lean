/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SwitchedReplicatorFlowLaw

open Domains.Biology.Dynamics.SwitchedReplicatorMutator Set
open scoped NNReal

-- Restart exactly at the terminal observation, so the remaining duration is zero.
example {q₁₂ q₂₁ x : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}
    (h : IsGoodPath q₁₂ q₂₁ i ω) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1)
    (s : ℝ≥0) :
    recover 0 0 0 1 (switchedPath 0 0 0 1 q₁₂ q₂₁ x i ω s)
      (fun _ => regime q₁₂ q₂₁ i ω s) 0 = switchedPath 0 0 0 1 q₁₂ q₂₁ x i ω s := by
  simpa using h.restart (b₁ := 0) (b₂ := 0) h₁ h₂ (μ₁ := 0) (μ₂ := 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hx s 0 (fun _ => regime q₁₂ q₂₁ i ω s)
    (by intro u hu; rw [nonpos_iff_eq_zero.mp hu, add_zero])
