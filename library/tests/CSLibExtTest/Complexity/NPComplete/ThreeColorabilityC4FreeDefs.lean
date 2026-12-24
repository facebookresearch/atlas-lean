/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4FreeDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free

open BitstringEncoding
open GraphColoring (Graph GraphColoringInstance)

-- A bare square is rejected, but adding one diagonal makes the same cycle permissible.
private def perimeter : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

example : threeColorabilityC4FreeDec (bitEncode ((4, perimeter, 3) : GraphColoringInstance)) =
    false := by
  have sq : Graph (4, perimeter, 3) = SimpleGraph.cycleGraph 4 := by
    ext x y
    revert x y
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have bad : ¬WellFormed (4, perimeter, 3) := fun h => h.1.2.2 (by rw [sq])
  simp [threeColorabilityC4FreeDec, bitDecode_bitEncode, bad]

example : threeColorabilityC4FreeDec
    (bitEncode ((4, (0, 2) :: perimeter, 3) : GraphColoringInstance)) = true := by
  let d : GraphColoringInstance := (4, (0, 2) :: perimeter, 3)
  have hw : WellFormed d := by
    refine ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, ?_⟩, rfl⟩
    rintro ⟨f⟩
    -- Vertex 0 is now adjacent to every other vertex, unlike any corner of the square.
    have universal : ∀ x : Fin 4, x ≠ 0 → (Graph d).Adj 0 x := by
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      decide
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective f.injective 0
    have opposite : ∀ i : Fin 4, ∃ j, j ≠ i ∧ ¬(SimpleGraph.cycleGraph 4).Adj i j := by decide
    obtain ⟨j, hji, h⟩ := opposite i
    apply h
    rw [← f.map_adj_iff, hi]
    exact universal _ (hi ▸ f.injective.ne hji)
  have hf : GraphColoring.GraphColoringFeasible d := by
    refine ⟨SimpleGraph.Coloring.mk (![0, 1, 2, 1] : Fin 4 → Fin 3) ?_⟩
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  change threeColorabilityC4FreeDec (bitEncode d) = true
  simp [threeColorabilityC4FreeDec, bitDecode_bitEncode, hw, hf]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free
