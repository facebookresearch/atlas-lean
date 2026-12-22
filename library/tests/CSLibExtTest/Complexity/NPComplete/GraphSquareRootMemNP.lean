/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphSquareRootMemNP

/-!
# Tests of the GRAPH SQUARE ROOT verifier guarantee
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphSquareRootMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot

-- Even a large binary vertex count need not force a long certificate for isolated vertices.
private theorem isolated (n : ℕ) :
    graphSquareRootDec (bitEncode ((n, []) : GraphSquareRootInstance)) = true := by
  classical
  simp only [graphSquareRootDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ⊥, ?_⟩
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- Repeating an edge in reverse does not change the graph but invalidates the instance.
private def repeated : GraphSquareRootInstance := (2, [(0, 1), (1, 0)])

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ n : ℕ, ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((n, []) : GraphSquareRootInstance)).length ∧
      R (bitEncode ((n, []) : GraphSquareRootInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length →
      R (bitEncode repeated, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  classical
  obtain ⟨p, R, hp, spec⟩ := graphSquareRoot_mem_NP
  refine ⟨p, R, hp, fun n => (spec _).mp (isolated n), ?_, ?_⟩
  · intro w hw
    refine Bool.eq_false_iff.mpr fun h => ?_
    have ha := (spec _).mpr ⟨w, hw, h⟩
    simp [graphSquareRootDec, repeated, WellFormed] at ha
  · intro w hw
    refine Bool.eq_false_iff.mpr fun h => ?_
    have ha := (spec [true]).mpr ⟨w, hw, h⟩
    have hd : bitDecode (α := GraphSquareRootInstance) [true] = none := rfl
    simp [graphSquareRootDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.GraphSquareRootMemNP
