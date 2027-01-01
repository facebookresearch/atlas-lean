/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThicknessChromaticNumber
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-! # Tests for CHROMATIC NUMBER on graphs of bounded thickness -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open ThicknessChromaticNumber
open Cslib.Complexity.Karp (edgeGraph)
open GraphColoring (GraphColoringInstance)

example : Cslib.Complexity.NPComplete (thicknessChromaticNumberDec 1) :=
  thicknessChromaticNumber_npComplete 1 le_rfl

private theorem triangle_adj : ∀ u v : Fin 3, u ≠ v →
    (edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).Adj u v := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj]
  decide

-- A triangle has a proper 3-coloring. Extra layers may be empty.
example (k : ℕ) (hk : 1 ≤ k) : thicknessChromaticNumberDec k
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : GraphColoringInstance)) = true := by
  simp only [thicknessChromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by unfold GraphColoring.WellFormed; decide,
    .of_isPlanar hk CompleteGraphFour.triangle_isPlanar, by decide, by decide⟩,
    SimpleGraph.colorable_of_fintype _⟩

-- It has no proper 2-coloring, whatever the number of layers.
example (k : ℕ) : thicknessChromaticNumberDec k
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 2) : GraphColoringInstance)) = false := by
  simp only [thicknessChromaticNumberDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, ⟨c⟩⟩
  have h : Function.Injective c := fun u v e =>
    by_contra fun huv => c.valid (triangle_adj u v huv) e
  exact absurd (Fintype.card_le_of_injective c h) (by simp)

-- The complete graph on five vertices is not planar, so one layer is not enough for it.
example : thicknessChromaticNumberDec 1 (bitEncode ((5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
    (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 5) : GraphColoringInstance)) = false := by
  simp only [thicknessChromaticNumberDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, ⟨f, hf⟩, -⟩, -⟩
  obtain rfl : f = fun _ => 0 := Subsingleton.elim _ _
  have h : (⊤ : SimpleGraph (Fin 5)).IsPlanar := by
    convert hf 0 using 1
    ext u v
    simp only [edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    decide +revert
  simpa using (h.degree_sum_bounds _ (by simp)).1

-- The number of colors must be positive and at most the number of vertices.
example (k : ℕ) : thicknessChromaticNumberDec k
    (bitEncode ((3, [], 0) : GraphColoringInstance)) = false := by
  simp [thicknessChromaticNumberDec, WellFormed]

example (k : ℕ) : thicknessChromaticNumberDec k
    (bitEncode ((3, [], 4) : GraphColoringInstance)) = false := by
  simp [thicknessChromaticNumberDec, WellFormed]

-- With no layers there is nowhere to put even one edge.
example : ¬ WellFormed 0 (2, [(0, 1)], 2) := by
  rintro ⟨_, ⟨f, _⟩, _⟩
  exact (f ⟨0, by decide⟩).elim0

example (k : ℕ) : thicknessChromaticNumberDec k [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [thicknessChromaticNumberDec, h]
