/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphThicknessTwoMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Verifier

/-!
# Tests for graph thickness at most two
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo

open BitstringEncoding ComplexityTheory GraphThickness PlanarKernelDegreeBounded

-- The same verifier accepts graphs with any number of isolated vertices, including zero,
-- and rejects both a failed parse and an edge repeated in reverse order.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    let accepts := fun x : List Bool => ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)
    (∀ n : ℕ, accepts (bitEncode ((n, []) : GraphThicknessTwoInstance))) ∧
    ¬ accepts [true] ∧
    ¬ accepts (bitEncode ((2, [(0, 1), (1, 0)]) : GraphThicknessTwoInstance)) := by
  obtain ⟨p, R, hR, h⟩ := graphThicknessTwo_mem_NP
  refine ⟨p, R, hR, fun n => (h _).mp ?_, fun hw => ?_, fun hw => ?_⟩
  · simp only [graphThicknessTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by simp [GraphThickness.WellFormed, withBound], ?_⟩
    apply GraphThicknessFeasible.of_isPlanar (by decide : 1 ≤ 2)
    exact Covers.planar (i := (n, [])) (w := []) (by simp [Covers, labels])
      (by simp [Kernel.WellFormed]) (by simp [Position]) (by simp [Apart])
  · have hd : bitDecode (α := GraphThicknessTwoInstance) [true] = none := rfl
    simpa [graphThicknessTwoDec, hd] using (h _).mpr hw
  · simpa [graphThicknessTwoDec, withBound, GraphThickness.WellFormed] using (h _).mpr hw

-- A split can put one edge in each layer, even if the two edges share a vertex.
example (n : ℕ) (hn : 3 ≤ n) :
    graphThicknessTwoDec (bitEncode ((n, [(0, 1), (1, 2)]) : GraphThicknessTwoInstance)) =
      true := by
  simp only [graphThicknessTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [GraphThickness.WellFormed, withBound]; omega, fun j => j, ?_⟩
  dsimp only [withBound]
  rw [Fin.forall_fin_two]
  constructor
  · apply Covers.planar (i := (n, [(0, 1)])) (w := [(0, 0, 0, false), (1, 1, 0, false)])
    all_goals simp [Covers, labels, Kernel.WellFormed, Position, Apart]
    omega
  · apply Covers.planar (i := (n, [(1, 2)])) (w := [(1, 0, 0, false), (2, 1, 0, false)])
    all_goals simp [Covers, labels, Kernel.WellFormed, Position, Apart]
    omega

end MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo
