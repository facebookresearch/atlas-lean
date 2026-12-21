/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.AdjoinedWordDistance
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode Submodule Matrix

private abbrev F := ZMod 2
private def G : Matrix (Fin 1) (Fin 5) F := !![1, 1, 0, 0, 0]
private abbrev C := ofGenerator G
private def v : Fin 5 → F := ![0, 0, 1, 1, 1]

-- The old distance is two, but the new row is at least three from every old word.
-- Hence row augmentation does not turn a weak distance promise ≥2 into a strict one >2.
private lemma oldDistance : C.minDist = 2 := by
  rw [minDist_eq_minWeight]
  apply le_antisymm
  · let x : Fin 1 → F := ![1]
    exact (minWeight_le (encode_mem_ofGenerator G x) (by decide +kernel)).trans
      (by decide +kernel)
  · apply le_minWeight_iff.mpr
    rintro _ ⟨x, rfl⟩ hn
    have h : ∀ m : Fin 1 → F, encode G m ≠ 0 → 2 ≤ hammingNorm (encode G m) := by decide +kernel
    exact_mod_cast h x hn

example : ((∃ c ∈ C, hammingDist v c ≤ 2) ↔ False) ∧ (C ⊔ F ∙ v).minDist = 2 := by
  have far : ∀ c ∈ C, 2 < hammingDist v c := by
    rintro _ ⟨x,rfl⟩
    exact (by decide +kernel : ∀ m : Fin 1 → F, 2 < hammingDist v (encode G m)) x
  have hn : v ∉ C := fun h ↦ by simpa using far v h
  refine ⟨⟨fun ⟨c,hc,h⟩ ↦ (far c hc).not_ge h, False.elim⟩, ?_⟩
  rw [minDist_adjoin_word C v hn, oldDistance, min_eq_left]
  exact le_iInf fun c ↦ by exact_mod_cast (far c c.prop).le

-- If v already belongs to C, adding it leaves C unchanged; v nevertheless has
-- distance zero from C. The explicit membership alternative is therefore necessary.
example : (∃ c ∈ C, hammingDist (0 : Fin 5 → F) c ≤ 0) ∧
    ¬ (C ⊔ F ∙ (0 : Fin 5 → F)).minDist ≤ 0 := by
  refine ⟨⟨0, C.zero_mem, by simp⟩, ?_⟩
  simp [oldDistance]
