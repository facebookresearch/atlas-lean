/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawMesh
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawColumns
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Routing
import MathlibExt.Data.List.ToChunksUniform

/-!
# The graph of a list of signed gates

Use one variable column per literal occurrence, leaving gaps
from equal names empty. With `n` gates the board has width
`8*n + 10` and height `20*n + 6`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding BitstringEncoding

/-- Board indexed by the number of occurrences and the packed gate count. -/
def gateBoard (gs : List Gate) := board (gs.flatMap names).length (packGates gs).length

/-- The graph instance of the packed, routed gates. -/
def gateGraph (gs : List Gate) :=
  (gateBoard gs).emit (weights (gs.flatMap names).length (packGates gs))

/-- The graph is well formed and feasible exactly when the original
gate list has a solution. -/
theorem gateGraph_iff (gs : List Gate) :
    WellFormed (gateGraph gs) ∧ RectilinearPlanarityFeasible (gateGraph gs) ↔ Soluble gs := by
  unfold gateGraph gateBoard
  rw [and_iff_right (Mesh.emit_wellFormed _ _), Mesh.emit_iff, routed_iff (packGates_bounded gs),
    packGates_iff]

/-- Both dimensions plus one are at most twenty times the encoded
gate-list length plus eleven. -/
theorem gateBoard_bound (gs : List Gate) :
    (gateBoard gs).w + 1 ≤ 20 * (bitEncode gs).length + 11 ∧
    (gateBoard gs).h + 1 ≤ 20 * (bitEncode gs).length + 11 := by
  have h : (gs.flatMap names).length = 4 * gs.length :=
    List.length_flatMap_of_const_length names gs (fun _ _ => rfl)
  have := PolyRaw.length_le_encode_list gs
  simp only [gateBoard, board, half, rowBase, h, packGates, List.length_map]
  omega

/-- The graph construction on gate lists is raw polynomial-time. -/
theorem gateGraph_raw : PolyRaw gateGraph := by
  have c := occurrences_raw.comp PolyRaw.length
  have w : PolyRaw (fun gs => (gateBoard gs).w) := (rawHalf c).natAdd (rawHalf c)
  have h : PolyRaw (fun gs => (gateBoard gs).h) :=
    ((rawBase c (packGates_raw.comp PolyRaw.length)).natAdd c).natAdd (PolyRaw.const 3)
  have hl := rawLinks (m := gateBoard) w h (Polynomial.C 20 * Polynomial.X + Polynomial.C 11)
    (fun gs => by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] using gateBoard_bound gs)
  exact rawEmit (m := gateBoard) (k := fun gs => weights (gs.flatMap names).length (packGates gs))
    w h hl (weights_raw (PolyRaw.fst.comp c) (PolyRaw.fst.comp packGates_raw) PolyRaw.snd)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
