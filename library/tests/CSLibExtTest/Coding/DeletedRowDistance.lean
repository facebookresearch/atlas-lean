/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.DeletedRowDistance
import Mathlib.Algebra.Field.ZMod

/-! # Nonbinary normalization and failure for a redundant generator -/

namespace Cslib.CodingTheory.LinearCodeTests.DeletedRowDistance

open LinearCode Matrix

private abbrev F := ZMod 3
private def G : Matrix (Fin 2) (Fin 3) F := !![1, 1, 1; 1, 1, 0]
private def m : Fin 2 → F := ![2, 1]
private lemma independent : LinearIndependent F G.row := linearIndependent_fin2.mpr (by decide)

-- The coefficients (2,1) yield 002. Normalizing at the first row gives 001, not 002.
example : encode G m = ![0, 0, 2] ∧ ∃ v ∈ deletedRowSpan G 0,
    G.row 0 - v = ![0, 0, 1] ∧ hammingDist (G.row 0) v = 1 := by
  obtain ⟨v, hv, he, hd⟩ := deletedRow_weight_witness G m 0 (by decide)
  rw [show (m 0)⁻¹ = 2 from inv_eq_of_mul_eq_one_right (by decide)] at he
  exact ⟨by decide, v, hv, he.trans (by decide), hd.trans (by decide)⟩

-- The retained row 110 is one unit from 111, attaining the code distance after deletion.
example : (ofGenerator G).minDist = 1 ∧
    (⨅ v : deletedRowSpan G 0, (hammingDist (G.row 0) v.val : ℕ∞)) = 1 := by
  let d (i : Fin 2) := ⨅ v : deletedRowSpan G i, (hammingDist (G.row i) v.val : ℕ∞)
  have h := (minDist_eq_iInf_deletedRow G independent).1
  change (ofGenerator G).minDist = ⨅ i, d i at h
  have hv : G.row 1 ∈ deletedRowSpan G 0 := Submodule.subset_span ⟨1, by decide, rfl⟩
  have hu : d 0 ≤ 1 := (iInf_le _ (⟨G.row 1, hv⟩ : deletedRowSpan G 0)).trans
    (by change (hammingDist (G.row 0) (G.row 1) : ℕ∞) ≤ 1; decide)
  have hlo : (ofGenerator G).minDist ≤ d 0 := h ▸ iInf_le d 0
  exact ⟨le_antisymm (hlo.trans hu) (one_le_minDist _),
    le_antisymm hu ((one_le_minDist _).trans hlo)⟩

-- With two identical nonzero rows, deletion gives distance zero although every nonzero word
-- of the full repetition code has weight three.
private def H : Matrix (Fin 2) (Fin 3) F := !![1, 1, 1; 1, 1, 1]

example : (ofGenerator H).minDist = 3 ∧
    (⨅ i, ⨅ v : deletedRowSpan H i, (hammingDist (H.row i) v.val : ℕ∞)) = 0 := by
  have hrow : H.row 0 ∈ ofGenerator H :=
    mem_ofGenerator_iff_mem_span_rows.mpr (Submodule.subset_span ⟨0, rfl⟩)
  constructor
  · apply le_antisymm ((minDist_le hrow (ofGenerator H).zero_mem (by decide)).trans (by decide))
    rw [minDist_eq_minWeight, le_minWeight_iff]
    rintro _ ⟨a, rfl⟩ hn
    exact_mod_cast (show ∀ b, encode H b ≠ 0 → 3 ≤ hammingNorm (encode H b) by decide) a hn
  · have hkeep : H.row 0 ∈ deletedRowSpan H 0 :=
      Submodule.subset_span ⟨1, by decide, by decide⟩
    apply le_antisymm _ bot_le
    exact (iInf_le _ (0 : Fin 2)).trans ((iInf_le _ (⟨H.row 0, hkeep⟩ : deletedRowSpan H 0)).trans
      (by simp))

end Cslib.CodingTheory.LinearCodeTests.DeletedRowDistance
