/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP

/-!
# 3-COLORABILITY OF C6-FREE GRAPHS NP membership tests

The tests decide the cycle on five vertices, which is accepted, the same graph with four colors,
the cycle on six vertices with a pendant edge, which GRAPH COLORING accepts but this problem
rejects, and that graph with one vertex written in two ways. They also run the module's check of
the two conditions the problem adds to GRAPH COLORING on these inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

-- The cycle `0 - 1 - 2 - 3 - 4 - 0`, written from its last edge, with three colors.
private abbrev pentagon : GraphColoringInstance := (5, [(4, 0), (3, 4), (2, 3), (1, 2), (0, 1)], 3)

-- A graph on five vertices has no induced cycle on six vertices, and the odd cycle is 3-colorable:
-- color the even vertices `0`, the odd ones `1`, and the vertex `4` with `2`.
private theorem pentagon_accepted : threeColorabilityC6FreeDec (bitEncode pentagon) = true := by
  simp only [threeColorabilityC6FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold GraphColoring.WellFormed; decide, rfl, fun ⟨f⟩ => ?_⟩,
    ⟨SimpleGraph.Coloring.mk (fun v => (⟨if v.val = 4 then 2 else v.val % 2, by split <;> omega⟩ :
      Fin 3)) fun {u v} huv => ?_⟩⟩
  · have := Fintype.card_le_of_injective f f.injective
    simp at this
  · simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all

-- With four colors the instance is not one of 3-COLORABILITY.
example : threeColorabilityC6FreeDec
    (bitEncode ((5, [(4, 0), (3, 4), (2, 3), (1, 2), (0, 1)], 4) : GraphColoringInstance)) =
      false := by
  simp only [threeColorabilityC6FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h, -⟩, -⟩
  exact absurd h (by decide)

-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` with the pendant edge `5 - 6`, with three colors.
private abbrev kite : GraphColoringInstance :=
  (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (5, 6)], 3)

-- The first six vertices induce the cycle on six vertices.
private theorem kite_isIndContained :
    (SimpleGraph.cycleGraph 6).IsIndContained (Graph kite) := by
  rw [SimpleGraph.isIndContained_iff_exists_comap_eq]
  refine ⟨Fin.castSuccEmb, ?_⟩
  ext a b
  simp only [SimpleGraph.comap_adj, Fin.coe_castSuccEmb, Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

private theorem kite_rejected : threeColorabilityC6FreeDec (bitEncode kite) = false := by
  simp only [threeColorabilityC6FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, h⟩, -⟩
  exact h kite_isIndContained

-- GRAPH COLORING accepts the same instance: color each vertex by its parity.
example : GraphColoring.graphColoringDec (bitEncode kite) = true := by
  simp only [GraphColoring.graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold GraphColoring.WellFormed; decide, ⟨SimpleGraph.Coloring.mk
    (fun v => (⟨v.val % 2, by omega⟩ : Fin 3)) fun {u v} huv => ?_⟩⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
  fin_cases u <;> fin_cases v <;> simp_all

-- The same instance with the vertex `5` written canonically, as the payload `[true, false, true]`,
-- in the edges `4 - 5` and `5 - 6`, and as `[true, false]`, which decodes to `5` too, in the edge
-- `5 - 0`.
private def kiteTwice : List Bool :=
  delimit [true, true, true] ++ (delimit (
    delimit (delimit [] ++ [true]) ++ delimit (delimit [true] ++ [false, true]) ++
    delimit (delimit [false, true] ++ [true, true]) ++
    delimit (delimit [true, true] ++ [false, false, true]) ++
    delimit (delimit [false, false, true] ++ [true, false, true]) ++
    delimit (delimit [true, false] ++ []) ++
    delimit (delimit [true, false, true] ++ [false, true, true])) ++ [true, true])

private theorem decode_kiteTwice :
    bitDecode (α := GraphColoringInstance) kiteTwice = some kite := by
  decide

example : threeColorabilityC6FreeDec kiteTwice = false := by
  simp only [threeColorabilityC6FreeDec, decode_kiteTwice, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, h⟩, -⟩
  exact h kite_isIndContained

/-! ### The check that the problem adds to GRAPH COLORING -/

-- The check accepts the pentagon: three colors, and no induced cycle on six vertices.
example : sideCheck (bitEncode pentagon) = true := by
  rw [sideCheck_iff (bitDecode_bitEncode _) (by unfold GraphColoring.WellFormed; decide)]
  refine ⟨rfl, fun ⟨f⟩ => ?_⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

-- The check finds the induced cycle when the vertex `5` is written in two ways.
example : sideCheck kiteTwice = false := by
  rw [Bool.eq_false_iff, ne_eq,
    sideCheck_iff decode_kiteTwice (by unfold GraphColoring.WellFormed; decide)]
  exact fun h => h.2 kite_isIndContained

-- The check rejects four colors by evaluation.
example : sideCheck (bitEncode ((4, [(0, 1), (2, 3)], 4) : GraphColoringInstance)) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP
