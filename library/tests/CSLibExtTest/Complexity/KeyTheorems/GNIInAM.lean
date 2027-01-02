/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.GNIInAM
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.KeyTheorems.GNIInAM.Tests

open BitstringEncoding Cslib.Complexity.Classes

private abbrev Edges := List (ℕ × ℕ)

example : graphNonIsoDec ∈ AM := graph_noniso_in_am

-- An ill-framed input is rejected, rather than interpreted as a non-isomorphic pair.
example : graphNonIsoDec [] = false := rfl

-- Loops count, including on a single vertex.
example : graphNonIsoDec (bitEncode (1, ([(0, 0)] : Edges), ([] : Edges))) = true := by
  simp only [graphNonIsoDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨f, _, hf⟩
  exact List.not_mem_nil ((hf 0 0).mp (by simp))

-- Out-of-range endpoints do not create edges.
example : graphNonIsoDec (bitEncode (1, ([(1, 1)] : Edges), ([] : Edges))) = false := by
  simp only [graphNonIsoDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_not]
  exact ⟨id, Function.bijective_id, fun a b => by simp [Fin.eq_zero a, Fin.eq_zero b]⟩

-- These edge lists differ in their labels and multiplicities, but the vertex swap is an isomorphism.
example : graphNonIsoDec
    (bitEncode (2, ([(0, 1), (0, 1)] : Edges), ([(1, 0)] : Edges))) = false := by
  simp only [graphNonIsoDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_not]
  refine ⟨Equiv.swap 0 1, (Equiv.swap (0 : Fin 2) 1).bijective, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

-- Forgetting edge direction makes these two graphs identical. Their unique loop fixes vertex zero.
example : graphNonIsoDec
    (bitEncode (2, ([(0, 0), (0, 1)] : Edges), ([(0, 0), (1, 0)] : Edges))) = true := by
  simp only [graphNonIsoDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨f, hbij, h⟩
  have h₀ := (h 0 0).mp (by decide)
  have h₁ := (h 0 1).mp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₀ h₁
  have he : (f 0).val = (f 1).val := by omega
  exact (by decide : (0 : Fin 2) ≠ 1) (hbij.1 (Fin.ext he))

end MetaMathlibExt.Complexity.KeyTheorems.GNIInAM.Tests
