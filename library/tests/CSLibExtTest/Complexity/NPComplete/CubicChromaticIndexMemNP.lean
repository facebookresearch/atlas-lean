/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicChromaticIndexMemNP

/-!
# Tests for CHROMATIC INDEX of cubic graphs in NP

The empty graph is cubic by vacuity. Adding an isolated vertex makes it noncubic,
even though it still admits an edge coloring. A reversed duplicate is not a simple edge list.
-/

namespace CSLibExtTest.Complexity.NPComplete.CubicChromaticIndexMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex

example : cubicChromaticIndexDec (bitEncode ((0, []) : CubicChromaticIndexInstance)) = true := by
  classical
  simp only [cubicChromaticIndexDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, fun v => Fin.elim0 v⟩, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩⟩
  intro e f h
  obtain ⟨-, v, -⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
  exact Fin.elim0 v

example : cubicChromaticIndexDec (bitEncode ((1, []) : CubicChromaticIndexInstance)) = false := by
  classical
  simp only [cubicChromaticIndexDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h⟩, -⟩
  have hd := h (⟨0, by decide⟩ : Fin 1)
  have hb := (Graph (1, [])).degree_lt_card_verts (⟨0, by decide⟩ : Fin 1)
  rw [hd, Fintype.card_fin] at hb
  exact (by decide : ¬ 3 < 1) hb

example : cubicChromaticIndexDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : CubicChromaticIndexInstance)) = false := by
  classical
  simp [cubicChromaticIndexDec, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ w, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := cubicChromaticIndex_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  have hd : bitDecode (α := CubicChromaticIndexInstance) [true] = none := rfl
  cases hr : R ([true], w) with
  | false => rfl
  | true =>
    have ha := (h [true]).mpr ⟨w, hw, hr⟩
    simp [cubicChromaticIndexDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.CubicChromaticIndexMemNP
