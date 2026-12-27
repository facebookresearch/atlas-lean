/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticIndexRegular

/-!
# CHROMATIC INDEX of regular graphs: boundary cases

The empty graph is regular vacuously, unlike a graph with one isolated vertex. Reversed
entries are forbidden even when the underlying graph is regular and colorable.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChromaticIndexRegular

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular

-- The three perfect matchings of K₄ give the color classes. Changing the color of (0, 1)
-- from 0 to 1 makes it conflict with (0, 2).
private def edges : List (ℕ × ℕ) := [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]

private def cert (a : ℕ) : Certificate :=
  (edges, [0, 0, 0, 0], [(a, 0, 1), (0, 2, 3), (1, 0, 2), (1, 1, 3), (2, 0, 3), (2, 1, 2)])

example : chromaticIndexRegularDec 3 (bitEncode ((4, edges) : ChromaticIndexRegularInstance)) =
    true := by
  classical
  simp only [chromaticIndexRegularDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound (c := cert 0) (by decide)

example : check 3 4 edges (cert 1) = false := by decide

example (k : ℕ) : chromaticIndexRegularDec k
    (bitEncode ((0, []) : ChromaticIndexRegularInstance)) = true := by
  classical
  simp only [chromaticIndexRegularDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, fun v => Fin.elim0 v⟩, ?_⟩
  have hempty : IsEmpty (Graph (0, [])).edgeSet := by
    constructor
    rintro ⟨⟨v, _⟩, _⟩
    exact Fin.elim0 v
  exact ⟨SimpleGraph.Coloring.mk isEmptyElim fun {v} => isEmptyElim v⟩

example : chromaticIndexRegularDec 3 (bitEncode ((1, []) : ChromaticIndexRegularInstance)) =
    false := by
  classical
  simp only [chromaticIndexRegularDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h⟩, -⟩
  have hd := (Graph (1, [])).degree_lt_card_verts (0 : Fin 1)
  rw [h.degree_eq, Fintype.card_fin] at hd
  contradiction

example : chromaticIndexRegularDec 1
    (bitEncode ((2, [(0, 1), (1, 0)]) : ChromaticIndexRegularInstance)) = false := by
  classical
  simp [chromaticIndexRegularDec, WellFormed]

example : chromaticIndexRegularDec 3 [true] = false := by
  have h : bitDecode (α := ChromaticIndexRegularInstance) [true] = none := rfl
  simp [chromaticIndexRegularDec, h]

example (k : ℕ) (hk : 3 ≤ k) : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ x, chromaticIndexRegularDec k x = true ↔
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true :=
  chromaticIndexRegular_mem_NP k hk

end CSLibExtTest.Complexity.NPComplete.ChromaticIndexRegular
