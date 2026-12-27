/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DistanceDChromaticNumber

/-! # Tests for DISTANCE-d CHROMATIC NUMBER -/

namespace MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber

open MetaMathlibExt.BitstringEncoding
open GraphColoring (Graph GraphColoringInstance)

example (d : ℕ) (hd : 2 ≤ d) : distanceDChromaticNumberDec d ∈ Cslib.Complexity.NP :=
  distanceDChromaticNumber_mem_NP d hd

-- Ordinary two-coloring would miss the conflict between 0 and 2. The second edge
-- is listed in reverse order, and the path has length exactly the distance bound.
private abbrev chain : GraphColoringInstance := (3, [(0, 1), (2, 1)], 2)

example : distanceDChromaticNumberDec 2 (bitEncode chain) = false := by
  simp only [distanceDChromaticNumberDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, c, hc⟩
  have a : (Graph chain).Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
  have b : (Graph chain).Adj 1 2 := ⟨by decide, Or.inr (by decide)⟩
  have different (u v : Fin 3) (hne : u ≠ v) (w : (Graph chain).Walk u v)
      (hl : w.length ≤ 2) : c u ≠ c v := by
    intro he
    exact (hc u v hne he w.bypass w.bypass_isPath).not_ge (w.length_bypass_le_length.trans hl)
  have h₁ := different 0 1 (by decide) (.cons a .nil) (by simp)
  have h₂ := different 1 2 (by decide) (.cons b .nil) (by simp)
  have h₃ := different 0 2 (by decide) (.cons a (.cons b .nil)) (by simp)
  have hk : chain.2.2 = 2 := rfl
  omega

-- A single color suffices for arbitrarily many isolated vertices.
example (d n : ℕ) : distanceDChromaticNumberDec d
    (bitEncode ((n + 1, [], 1) : GraphColoringInstance)) = true := by
  simp only [distanceDChromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, GraphColoring.WellFormed], fun _ => 0, ?_⟩
  intro u v h _ p _
  have ha := p.adj_snd (p.not_nil_of_ne h)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha

-- The color bound must be positive and cannot exceed the vertex count.
example : distanceDChromaticNumberDec 2
    (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  simp [distanceDChromaticNumberDec, bitDecode_bitEncode, WellFormed]

example : distanceDChromaticNumberDec 2
    (bitEncode ((1, [], 2) : GraphColoringInstance)) = false := by
  simp [distanceDChromaticNumberDec, bitDecode_bitEncode, WellFormed]

example (d : ℕ) : distanceDChromaticNumberDec d [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [distanceDChromaticNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber
