/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TensorTestability

/-! Degenerate cases of the testability notions for tensor codes. -/

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

-- With constant `0`, every tensor code is agreement testable: take the zero word.
example {n₁ n₂ : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂)) :
    TensorAgreementTestable C₁ C₂ 0 := by
  intro c _ r _
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [zero_mul]
  positivity

-- With constant `0`, every tensor code is robustly testable.
example {n₁ n₂ : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂)) :
    TensorRobustlyTestable C₁ C₂ 0 := by
  intro f
  rw [zero_mul]
  have ha : 0 ≤ ⨅ a : columnCode C₁ (Fin n₂), (hammingDist f (a : Fin n₁ × Fin n₂ → ZMod 2) : ℝ) :=
    Real.iInf_nonneg fun _ => Nat.cast_nonneg _
  have hb : 0 ≤ ⨅ b : rowCode (Fin n₁) C₂, (hammingDist f (b : Fin n₁ × Fin n₂ → ZMod 2) : ℝ) :=
    Real.iInf_nonneg fun _ => Nat.cast_nonneg _
  positivity

-- With no columns, every constant works.
example {n₁ : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin 0))
    (κ : ℝ) : TwoSidedRobust C₁ C₂ κ := by
  constructor <;>
  · intro c _ r _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    have h : ∀ x : Fin n₁, (fun j : Fin 0 => r (x, j)) = fun _ => 0 :=
      fun _ => funext fun j => j.elim0
    simp [h]
