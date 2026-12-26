/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.LinearCodeDescription
import Mathlib.Tactic

open Matrix Module Cslib.CodingTheory LinearCode

namespace CSLibExtTest.Coding.LinearCodeDescription

-- For positive length, the empty generator represents the zero code, whereas the empty
-- check matrix represents the whole space. These descriptions have different tags.
example {F : Type*} [Field F] (n : ℕ) (hn : 0 < n) :
    ∃ (db : Matrix (Fin 0) (Fin n) F ⊕ Matrix (Fin (n - 0)) (Fin n) F)
      (dt : Matrix (Fin n) (Fin n) F ⊕ Matrix (Fin (n - n)) (Fin n) F),
      db.isLeft = true ∧ db.elim ofGenerator ofParityCheck = ⊥ ∧
        dt.isLeft = false ∧ dt.elim ofGenerator ofParityCheck = ⊤ := by
  have hb : finrank F (⊥ : LinearCode F (Fin n)) = 0 := by simp
  have ht : finrank F (⊤ : LinearCode F (Fin n)) = n := by simp
  have h₁ := compactMatrixDescription_spec _ hb
  have h₂ := compactMatrixDescription_spec _ ht
  exact ⟨_, _, by simpa using h₁.2.2, h₁.1, by simpa [hn.ne'] using h₂.2.2, h₂.1⟩

-- In the rational plane x+y+z=0, (1,-1,0) is a codeword and (1,0,0) is not. The
-- chosen description has one row of checks, costs three entries, and decodes that plane.
private def checkRow : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of fun _ _ ↦ 1
private noncomputable abbrev plane := ofParityCheck checkRow

private lemma plane_rank : finrank ℚ plane = 2 := by
  have h : Function.Surjective checkRow.mulVecLin := by
    intro y
    refine ⟨![y 0, 0, 0], funext fun i ↦ ?_⟩
    fin_cases i
    simp [mulVec, dotProduct, checkRow, Fin.sum_univ_three]
  rw [finrank_ofParityCheck, ← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr h]
  simp

example : let d := compactMatrixDescription plane plane_rank
    d.isLeft = false ∧ d.elim (fun _ ↦ 6) (fun _ ↦ 3) = 3 ∧
      ![1, -1, 0] ∈ d.elim ofGenerator ofParityCheck ∧
      ![1, 0, 0] ∉ d.elim ofGenerator ofParityCheck := by
  intro d
  obtain ⟨hd, hc, ht⟩ := compactMatrixDescription_spec plane plane_rank
  refine ⟨ht, hc, ?_, ?_⟩
  · rw [show d.elim ofGenerator ofParityCheck = plane from hd, mem_ofParityCheck]
    ext i
    fin_cases i
    norm_num [syndrome, mulVec, dotProduct, Fin.sum_univ_three, checkRow]
  · rw [show d.elim ofGenerator ofParityCheck = plane from hd, mem_ofParityCheck]
    intro h
    have := congrFun h 0
    norm_num [syndrome, mulVec, dotProduct, Fin.sum_univ_three, checkRow] at this

end CSLibExtTest.Coding.LinearCodeDescription
