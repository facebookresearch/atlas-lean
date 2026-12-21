/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ListColoringMemNP

/-!
# Certificates for LIST COLORING

Colors need not be vertex numbers. Conversely, a proper choice of colors cannot make an
edge list containing both orientations well formed, or fill an isolated vertex's empty list.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ListColoring

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ x : List Bool, (∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ↔
      listColoringDec x = true := by
  obtain ⟨p, V, hV, h⟩ := listColoring_mem_NP
  exact ⟨p, V, hV, fun x => (h x).symm⟩

example : listColoringDec (bitEncode ((2, [(0, 1)], [[1024], [0]]) : ListColoringInstance)) =
    true := by
  simp only [listColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [1024, 0], rfl, by decide, by decide⟩

example : listColoringDec (bitEncode
    ((2, [(0, 1), (1, 0)], [[1024], [0]]) : ListColoringInstance)) = false := by
  have h : ¬ WellFormed (2, [(0, 1), (1, 0)], [[1024], [0]]) := by unfold WellFormed; decide
  simp [listColoringDec, bitDecode_bitEncode, h]

example : listColoringDec (bitEncode ((1, [], [[]]) : ListColoringInstance)) = false := by
  have h : ¬ ListColoringFeasible (1, [], [[]]) := by
    rintro ⟨c, -, hc, -⟩
    simpa using hc 0 (by decide)
  simp [listColoringDec, bitDecode_bitEncode, h]
