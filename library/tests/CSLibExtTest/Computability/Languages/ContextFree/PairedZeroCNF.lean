/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.PairedZeroCNF

/-! # Nullable start, terminal parity and separate local wrappers -/

namespace CSLibExtTest.PairedZeroCNF

open _root_.PairedZeroCNF Cslib.Language

-- Replacing the example by a minimal grammar for the same language would lose these counts.
example : original.rules.card = 5 ∧ normalized.rules.card = 17 := by decide

example : [] ∈ normalized.language ∧ List.replicate 6 false ∈ normalized.language := by
  rw [conversion_correct.2.1, conversion_correct.1]
  exact ⟨⟨0,rfl⟩,⟨3,rfl⟩⟩

-- Check the two independent obstructions: a wrong letter at even length, or odd length.
example : [true,true] ∉ normalized.language ∧ [false,false,false] ∉ original.language := by
  rw [conversion_correct.2.1, conversion_correct.1]
  constructor
  · rintro ⟨k,h⟩
    have hmem : true ∈ List.replicate (2*k) false := h ▸ (by decide : true ∈ [true,true])
    simp at hmem
  · rintro ⟨k,h⟩
    have hlen := congrArg List.length h
    simp at hlen
    omega

-- The original noninitial nullable production specifically violates normal form.
example : ¬ IsChomskyNormalForm original := by
  intro h
  have hr := h.1 (⟨1,[]⟩ : ContextFreeRule Bool (Fin 2)) (by decide)
  simp [original] at hr

end CSLibExtTest.PairedZeroCNF
