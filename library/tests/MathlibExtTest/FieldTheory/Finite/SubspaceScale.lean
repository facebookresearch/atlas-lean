/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.SubspaceScale
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Tests for multiplication on finite-field subspaces -/

open scoped Pointwise
open Module

-- The base size is a prime power, and an extension of degree n has the required size.
example {K F : Type*} [Field K] [Field F] [Finite K] [Finite F] [Algebra K F]
    {n : ℕ} (hn : finrank K F = n) : IsPrimePow (Nat.card K) ∧ Nat.card F = Nat.card K ^ n := by
  let _ := Fintype.ofFinite K
  exact ⟨by rw [Nat.card_eq_fintype_card]; exact FiniteField.isPrimePow_card K,
    by rw [Module.natCard_eq_pow_finrank (K := K), hn]⟩

-- The smallest admissible dimensions are k = 3 and n = 4. Construct the subspace over
-- the two-element field, but allow every nonzero scalar of the sixteen-element field.
example (c : (GaloisField 2 4)ˣ) :
    ∃ V : Submodule (ZMod 2) (GaloisField 2 4), finrank (ZMod 2) V = 3 ∧
      let W := (c : GaloisField 2 4) • V
      finrank (ZMod 2) W = 3 ∧ ∀ y, y ∈ W ↔ (c : GaloisField 2 4)⁻¹ * y ∈ V := by
  have hn : finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank
    (show 3 ≤ finrank (ZMod 2) (GaloisField 2 4) by rw [hn]; decide)
  let V := Submodule.span (ZMod 2) (Set.range b)
  have hV : finrank (ZMod 2) V = 3 := by simpa [V] using finrank_span_eq_card hb
  obtain ⟨-, hW, e, hfwd, hinv, -⟩ :=
    SubspaceScale.scalarImage (by decide) (by decide) hn V hV c
  refine ⟨V, hV, hW, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact hinv ⟨y, hy⟩ ▸ (e.symm ⟨y, hy⟩).property
  · have h := (hfwd ⟨_, hy⟩).trans (mul_inv_cancel_left₀ c.ne_zero y)
    exact h ▸ (e ⟨_, hy⟩).property
