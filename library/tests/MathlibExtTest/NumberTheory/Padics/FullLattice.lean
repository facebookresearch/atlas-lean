/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.Padics.FullLattice

open Submodule

variable {p : ℕ} [Fact p.Prime]

-- The empty basis works in dimension zero.
example : (⊥ : Submodule ℤ_[p] (Fin 0 → ℚ_[p])).HasFullPadicBasis := by
  have := IsLattice.of_fg ℚ_[p] (M := (⊥ : Submodule ℤ_[p] (Fin 0 → ℚ_[p]))) fg_bot
  refine (isFullLattice_iff_hasFullPadicBasis _).mp ⟨?_⟩
  apply top_unique
  intro x _
  rw [Subsingleton.elim x 0]
  exact zero_mem _

-- It does not work for the zero submodule of a line.
example : ¬ (⊥ : Submodule ℤ_[p] ℚ_[p]).HasFullPadicBasis := by
  intro h
  have hspan := ((isFullLattice_iff_hasFullPadicBasis _).mpr h).span_eq_top
  simp at hspan
