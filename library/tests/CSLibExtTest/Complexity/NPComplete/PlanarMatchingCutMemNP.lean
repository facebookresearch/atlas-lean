/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarMatchingCutMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime

/-!
# Tests for planar MATCHING CUT certificates
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut

open BitstringEncoding ComplexityTheory MatchingCut PlanarKernelDegreeBounded

-- Two isolated vertices need opposite colors but no drawing rows. A failed decode has
-- no bounded witness for the same verifier.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((2, []) : MatchingCutInstance)).length ∧
      R (bitEncode ((2, []) : MatchingCutInstance), w)) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ R ([true], w) := by
  obtain ⟨p, R, hR, h⟩ := planarMatchingCut_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, ?_⟩
  · simp only [planarMatchingCutDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by simp [MatchingCut.WellFormed], ?_⟩, fun v => v == 0, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_⟩
    · exact Covers.planar (i := (2, [])) (w := []) (by simp [Covers, labels])
        (by simp [Kernel.WellFormed]) (by simp [Position]) (by simp [Apart])
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  · intro hw
    have hn : bitDecode (α := MatchingCutInstance) [true] = none := rfl
    simpa [planarMatchingCutDec, hn] using (h [true]).mpr hw

-- A reversed edge is a legal second arc for the drawing, but not a legal second edge
-- for MATCHING CUT.
example :
    let i : MatchingCutInstance := (2, [(0, 1), (1, 0)])
    planarDec (bitEncode i) = true ∧ planarMatchingCutDec (bitEncode i) = false := by
  intro i
  have hw : Kernel.WellFormed i := by simp [Kernel.WellFormed, i]
  have hm : ¬ MatchingCut.WellFormed i := by simp [MatchingCut.WellFormed, i]
  simp only [planarDec, planarMatchingCutDec, bitDecode_bitEncode, decide_eq_true_eq,
    decide_eq_false_iff_not]
  refine ⟨⟨hw, ?_⟩, fun h => hm h.1.1⟩
  apply Covers.planar (w := [(0, 0, 0, false), (1, 1, 0, false)]) _ hw
  all_goals simp [i, Covers, labels, Position, Apart]

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut
