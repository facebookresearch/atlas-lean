/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.CentrosymmetricMarkov

/-! # Same-index cross-half transitions -/

@[expose] public section

open Matrix Matrix.Centrosymmetric ProbabilityTheory

example (v : ℝ) :
    IsRateMatrix (substitutionMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) (of fun _ _ => v)) ↔
      v ≤ 0 := by
  rw [isRateMatrix_iff]
  constructor
  · rintro ⟨_, _, h⟩
    simpa using h 0 0
  · intro h
    exact ⟨⟨by simp, by simp⟩, fun i j hn => (hn (Subsingleton.elim i j)).elim, by simpa⟩

-- For an order-three matrix, the fixed middle state contributes twice to its paired column
-- if the two entries in that row agree; its diagonal entry is not doubled.
example (M : Matrix ((Fin 1 ⊕ Unit) ⊕ Fin 1) ((Fin 1 ⊕ Unit) ⊕ Fin 1) ℝ) :
    oddPositive M (.inr ()) (.inl 0) =
      M (.inl (.inr ())) (.inl (.inl 0)) + M (.inl (.inr ())) (.inr 0) ∧
      oddPositive M (.inr ()) (.inr ()) = M (.inl (.inr ())) (.inl (.inr ())) := ⟨rfl, rfl⟩
