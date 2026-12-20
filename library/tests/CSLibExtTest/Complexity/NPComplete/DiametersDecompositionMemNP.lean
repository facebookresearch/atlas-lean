/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DiametersDecompositionMemNP

/-! # Boundary cases for DIAMETERS DECOMPOSITION -/

namespace CSLibExtTest.Complexity.NPComplete.DiametersDecompositionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

-- A singleton has two disjoint empty factors, both of diameter zero.
private def singletonBits := bitEncode ((1, [], 1) : GraphColoringInstance)

private theorem singleton_yes : diametersDecompositionDec singletonBits = true := by
  classical
  simp only [diametersDecompositionDec, singletonBits, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed],
    ⊥, ⊥, ?_, disjoint_bot_left, rfl, ?_⟩
  · ext x y
    simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph]
  · change (⊥ : SimpleGraph (Fin 1)).ediam ≤ 1
    rw [SimpleGraph.ediam_eq_zero_of_subsingleton]
    exact zero_le

-- With two vertices and no edges the diameters still agree, but are infinite.
example : diametersDecompositionDec (bitEncode ((2, [], 5) : GraphColoringInstance)) = false := by
  classical
  simp only [diametersDecompositionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, G, H, he, -, -, hle⟩
  have h : G ⊔ H = ⊥ := by
    rw [he]
    ext x y
    simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph]
  have hg := (sup_eq_bot_iff.mp h).1
  change G.ediam ≤ (5 : ℕ∞) at hle
  rw [hg, SimpleGraph.ediam_bot] at hle
  exact (ENat.natCast_ne_top 5) (top_unique hle)

example : diametersDecompositionDec (bitEncode ((0, [], 1) : GraphColoringInstance)) = false := by
  classical
  simp [diametersDecompositionDec, WellFormed]

example : diametersDecompositionDec (bitEncode ((1, [], 0) : GraphColoringInstance)) = false := by
  classical
  simp [diametersDecompositionDec, WellFormed]

example : diametersDecompositionDec [true] = false := by
  have hx : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [diametersDecompositionDec, hx]

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
      ∃ w : List Bool, w.length ≤ p.eval singletonBits.length ∧ v (singletonBits, w) = true := by
  obtain ⟨p, v, hv, h⟩ := diametersDecomposition_mem_NP
  exact ⟨p, v, hv, (h _).mp singleton_yes⟩

end CSLibExtTest.Complexity.NPComplete.DiametersDecompositionMemNP
