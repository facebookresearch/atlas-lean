/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HPFolding3DMemNP
import Mathlib.Data.Fin.VecNotation

/-! # Tests for cubic HP folding -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HPFolding
open MetaMathlibExt.Complexity.NPComplete.HPFolding3D
open StatMech.Lattice

-- Three sides of a unit square give the two terminal H residues one contact.
private theorem square : hpFoldingDec 3 (bitEncode ([true, false, false, true], 1)) = true := by
  classical
  simp only [hpFoldingDec, bitDecode_bitEncode, decide_eq_true_eq]
  let f : Fin 4 → Site 3 := ![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![0, 0, 1]]
  refine ⟨f, ⟨?_, ?_⟩, Finset.card_pos.mpr ⟨(0, 3), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by decide, rfl, rfl, ?_⟩⟩⟩
  · unfold Function.Injective
    change ∀ ⦃a b : Fin 4⦄, f a = f b → a = b
    unfold f
    decide
  · change ∀ a b : Fin 4, b.val = a.val + 1 → (hypercubicLattice 3).Adj (f a) (f b)
    simp only [hypercubicLattice_adj, f]
    decide
  · rw [hypercubicLattice_adj]
    unfold f
    decide

-- Two consecutive H residues cannot contribute a contact, even though they must be adjacent.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, R (bitEncode ([true, false, false, true], 1), w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode ([true, true], 1)).length →
      R (bitEncode ([true, true], 1), w) = false := by
  classical
  obtain ⟨p, R, hR, spec⟩ := hpFolding3D_mem_NP
  obtain ⟨w, _, hw⟩ := (spec _).mp square
  refine ⟨p, R, hR, ⟨w, hw⟩, fun y hy => ?_⟩
  rw [Bool.eq_false_iff]
  intro hv
  have h := (spec _).mpr ⟨y, hy, hv⟩
  simp only [hpFoldingDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  obtain ⟨f, _, hk⟩ := h
  obtain ⟨⟨a, b⟩, hm⟩ := Finset.card_pos.mp hk
  have hl := (Finset.mem_filter.mp hm).2.1
  change a.val + 1 < b.val at hl
  have hb : b.val < 2 := b.isLt
  omega

example : hpFoldingDec 3 (bitEncode (([] : List Bool), 0)) = true := by
  simp only [hpFoldingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨Fin.elim0, ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩, Nat.zero_le _⟩

-- The initial delimiter is incomplete.
example : hpFoldingDec 3 [true] = false := rfl
