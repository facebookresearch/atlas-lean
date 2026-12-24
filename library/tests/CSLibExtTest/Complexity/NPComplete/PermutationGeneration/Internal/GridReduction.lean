/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction

/-!
Tests for `CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction`:
1. `gjmpPerm`, `gjmpSubsets`, and `gjmpInst` on a 1-source DAG (`K = 1`, `bSink = 2`, path
   `0 → 1 → 2`).
2. Index layout helpers (`colK`, `layerSz`, `layerBase`, `colBEnd`, `colBSink`, `sVtx`, `sEdge`,
   `vA`, `vB1`, `vB2`, `vG`, `vD1`, `vD2`, `vE`, `tVtx`, `tEdge`) for `n = 2`, `m = 1`.
3. `colInst 2 [(0, 1)]` point count (`40`), subset count (`36`), and `colPreds 2 [(0, 1)]` on
   source, layer (`vA`, `vB1`, `vB2`, `vG` at both endpoints, `vD1`, `vD2`), end (`vE`), and sink
   (`tVtx`, `tEdge`) vertices.
4. `colInst_wellFormed` on the single-edge graph `n = 2`, `es = [(0, 1)]`.
5. `colInst_feasible_iff` on a 3-colorable instance (`n = 2`, `es = [(0, 1)]`, feasible) and a
   non-3-colorable instance (`K₄`, `n = 4`, infeasible).
-/

namespace CSLibExtTest.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction

open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration
open MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal

private def smallPreds (x : ℕ) : List ℕ :=
  if x = 1 then [0] else if x = 2 then [1] else []

example : gjmpPerm 1 2 = [2, 0, 1] := rfl

example : gjmpSubsets 1 2 smallPreds = [[1, 0], [2, 1], [0, 1]] := rfl

example : gjmpInst 1 2 smallPreds = ([2, 0, 1], [[1, 0], [2, 1], [0, 1]]) := rfl

example : colK 2 1 = 5 ∧ layerSz 2 = 24 ∧ layerBase 2 1 0 = 5 ∧
    colBEnd 2 1 = 29 ∧ colBSink 2 1 = 35 := by
  decide

example : sVtx 0 = 0 ∧ sVtx 1 = 1 ∧ sEdge 2 1 0 0 = 2 ∧
    vA 2 1 0 0 0 = 5 ∧ vB1 2 1 0 0 = 11 ∧ vB2 2 1 0 0 = 14 ∧
    vG 2 1 0 0 0 = 17 ∧ vD1 2 1 0 0 = 23 ∧ vD2 2 1 0 0 = 26 ∧
    vE 2 1 0 0 = 29 ∧ tVtx 2 1 0 = 35 ∧ tEdge 2 1 0 0 = 37 := by
  decide

example : (colInst 2 [(0, 1)]).1.length = 40 := rfl

example : (colInst 2 [(0, 1)]).2.length = 36 := rfl

example : colPreds 2 [(0, 1)] (sVtx 0) = [] := rfl
example : colPreds 2 [(0, 1)] (vA 2 1 0 0 0) = [sVtx 0] := rfl
example : colPreds 2 [(0, 1)] (vB1 2 1 0 0) = [sEdge 2 1 0 0] := rfl
example : colPreds 2 [(0, 1)] (vB2 2 1 0 0) = [sEdge 2 1 0 0] := rfl
example : colPreds 2 [(0, 1)] (vG 2 1 0 0 0) = [vA 2 1 0 0 0, vB1 2 1 0 0] := rfl
example : colPreds 2 [(0, 1)] (vG 2 1 0 0 1) = [vA 2 1 0 0 1, vB2 2 1 0 0] := rfl
example : colPreds 2 [(0, 1)] (vD1 2 1 0 0) = [vG 2 1 0 0 0] := rfl
example : colPreds 2 [(0, 1)] (vD2 2 1 0 0) = [vG 2 1 0 0 1] := rfl
example : colPreds 2 [(0, 1)] (vE 2 1 0 0) = [vG 2 1 0 0 0] := rfl
example : colPreds 2 [(0, 1)] (tVtx 2 1 0) = [vE 2 1 0 0, vE 2 1 1 0, vE 2 1 2 0] := rfl
example : colPreds 2 [(0, 1)] (tEdge 2 1 0 0) = [vD1 2 1 0 0, vD2 2 1 0 0] := rfl

example : WellFormed (colInst 2 [(0, 1)]) :=
  colInst_wellFormed (by decide) (by decide) (by decide)

example : PermutationGenerationFeasible (colInst 2 [(0, 1)]) :=
  (colInst_feasible_iff (by decide) (by decide) (by decide)).2
    ⟨fun v => if v = 0 then 0 else 1, by decide⟩

private def k4Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

example : ¬ PermutationGenerationFeasible (colInst 4 k4Edges) := by
  rw [colInst_feasible_iff (by decide) (by decide) (by decide)]
  rintro ⟨c, hc⟩
  have h01 : c 0 ≠ c 1 := hc (0, 1) (by decide)
  have h02 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h03 : c 0 ≠ c 3 := hc (0, 3) (by decide)
  have h12 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have h13 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h23 : c 2 ≠ c 3 := hc (2, 3) (by decide)
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  have h3 := (c 3).isLt
  have n01 : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have n02 : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
  have n03 : (c 0).val ≠ (c 3).val := fun h => h03 (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => h12 (Fin.ext h)
  have n13 : (c 1).val ≠ (c 3).val := fun h => h13 (Fin.ext h)
  have n23 : (c 2).val ≠ (c 3).val := fun h => h23 (Fin.ext h)
  omega

end CSLibExtTest.Complexity.NPComplete.PermutationGeneration.Internal.GridReduction
