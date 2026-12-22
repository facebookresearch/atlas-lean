/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import Mathlib.Data.Fintype.Card

/-!
# Sparse code generation certificates

With no instructions the entire variable set is absent from the targets. Check the
capacity boundary for arbitrary binary counts, and exercise the two-byte alternative
at exactly the span bound.
-/

namespace CSLibExtTest.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations
  (CodeGenerationUnfixedVariableLocationsFeasible)
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound

private abbrev emptyCode (m M : ℕ) : CodeGenerationUnfixedVariableLocationsFixedBoundInstance :=
  (m, [], M)

private theorem emptyCode_iff (m M : ℕ) :
    codeGenerationUnfixedVariableLocationsFixedBoundDec (bitEncode (emptyCode m M)) = true ↔
      0 < M ∧ m ≤ M := by
  simp only [codeGenerationUnfixedVariableLocationsFixedBoundDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  dsimp only [CodeGenerationUnfixedVariableLocationsFixedBoundFeasible,
    CodeGenerationUnfixedVariableLocationsFeasible, withBound, emptyCode, List.length_nil]
  constructor
  · rintro ⟨hw, f, hb, hi, -⟩
    have h (v : Fin m) : 1 ≤ f (.inr v) ∧ f (.inr v) ≤ M := hb _
    let g : Fin m → Fin M := fun v => ⟨f (.inr v) - 1, by have := h v; omega⟩
    have hg : Function.Injective g := by
      intro v w he
      have he' : f (.inr v) - 1 = f (.inr w) - 1 := congrArg Fin.val he
      exact Sum.inr.inj (hi (by have := h v; have := h w; omega))
    exact ⟨hw.2.2, by simpa using Fintype.card_le_of_injective g hg⟩
  · rintro ⟨hM, hm⟩
    refine ⟨⟨by simp [withBound], Nat.zero_lt_succ 30, hM⟩,
      Sum.elim (Fin.elim0 : Fin 0 → ℕ) (fun v : Fin m => v.val + 1), ?_, ?_, ?_, ?_⟩
    · rintro (x | v)
      · exact Fin.elim0 x
      · change 1 ≤ v.val + 1 ∧ v.val + 1 ≤ M
        omega
    · rintro (x | v) (y | w) he
      · exact Fin.elim0 x
      · exact Fin.elim0 x
      · exact Fin.elim0 y
      · exact congrArg Sum.inr (Fin.ext (Nat.add_right_cancel he))
    · intro x
      exact Fin.elim0 x
    · intro x
      exact Fin.elim0 x

-- The same polynomial verifier handles arbitrarily many unused variables and malformed input.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ m M, (∃ w : List Bool, w.length ≤ p.eval (bitEncode (emptyCode m M)).length ∧
      V (bitEncode (emptyCode m M), w) = true) ↔ 0 < M ∧ m ≤ M) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval 1 ∧ V ([true], w) = true := by
  obtain ⟨p, V, hV, he⟩ := codeGenerationUnfixedVariableLocationsFixedBound_mem_NP
  refine ⟨p, V, hV, fun m M => (he _).symm.trans (emptyCode_iff m M), ?_⟩
  exact fun h => Bool.false_ne_true ((he [true]).mpr h)

-- Address 1 targets address 32. Byte 2 is reserved; the variables occupy 3 through 32.
example : CodeGenerationUnfixedVariableLocationsFixedBoundFeasible (30, [(1, 29)], 32) := by
  dsimp only [CodeGenerationUnfixedVariableLocationsFixedBoundFeasible,
    CodeGenerationUnfixedVariableLocationsFeasible, withBound, List.length_cons, List.length_nil]
  refine ⟨Sum.elim (fun _ => 1) (fun v => v.val + 3), ?_, ?_, ?_, ?_⟩
  · rintro (x | v) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
  · rintro (x | v) (y | w) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> omega
  · intro x y h
    omega
  · intro x
    refine Or.inr ⟨by change 2 ≤ 32; decide, ?_⟩
    rintro ⟨y | v, h⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;> omega

end CSLibExtTest.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound
