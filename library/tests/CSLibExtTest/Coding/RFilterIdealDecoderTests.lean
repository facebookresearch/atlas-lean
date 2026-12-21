/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.RFilterIdealDecoder
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Tests for the filter and ideal decoder -/

open scoped Matrix
open Matrix Cslib.CodingTheory.QuantumCode Cslib.CodingTheory.CSS
open WantedExt.QuantumInformation.RFilterIdealDecoderWanted

namespace Cslib.CodingTheory.QuantumCode.Tests

-- The filter fixes each corrupted codeword, without a bound on r in terms of t.
private theorem filter_fixes_pauli {n t r : ℕ} {Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)}
    (hQ : IsNKDQuantumCode n 1 (2 * t + 1) Q) {ψ : (Fin n → ZMod 2) → ℂ} (hψ : ψ ∈ Q)
    {a b : Fin n → ZMod 2} (hw : pauliWeight a b ≤ r) :
    (rFilterIdealDecoder n t r Q hQ).val.1 *ᵥ (pauli a b *ᵥ ψ) = pauli a b *ᵥ ψ := by
  let p := rFilterIdealDecoder n t r Q hQ
  have hx : pauli a b *ᵥ ψ ∈ LinearMap.range (Matrix.toLin' p.val.1) := by
    rw [p.property.2.2.1]
    exact Submodule.subset_span ⟨ψ, hψ, a, b, hw, rfl⟩
  obtain ⟨x, hx⟩ := hx
  change p.val.1 *ᵥ (pauli a b *ᵥ ψ) = _
  rw [← hx, Matrix.toLin'_apply, Matrix.mulVec_mulVec, p.property.2.1]

local notation "Bit" => (Fin 1 → ZMod 2)
local notation "Full" => (⊤ : Submodule ℂ (Bit → ℂ))

-- The full one-qubit space has distance one. With t = 0 the same decoder recovers
-- even off-diagonal operators, and r may exceed the block length.
private theorem full_qubit_round_trip : ∃ hQ : IsNKDQuantumCode 1 1 (2 * 0 + 1) Full,
    let p := (rFilterIdealDecoder 1 0 2 Full hQ).val
    ∀ ρ : Matrix Bit Bit ℂ, CompletelyPositiveMap.krausLinearMap p.2.2.2
      (p.2.1 * ρ * p.2.1ᴴ) = ρ := by
  obtain ⟨d, hd, h⟩ := exists_isNKDQuantumCode (k := 1) Full le_rfl (by
    simp [Module.finrank_fintype_fun_eq_card])
  have heq : d = 1 := le_antisymm hd h.2.2.1
  subst d
  refine ⟨h, fun ρ => ?_⟩
  have hI : pauli (0 : Bit) 0 = 1 := by
    ext i j
    simp [pauli, Matrix.one_apply, sign_zero]
  simpa only [hI, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    (rFilterIdealDecoder 1 0 2 Full h).property.2.2.2.2.2.2 ρ 0 0 (by simp [pauliWeight])

end Cslib.CodingTheory.QuantumCode.Tests
