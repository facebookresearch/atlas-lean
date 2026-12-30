/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Coordinates

/-!
# Local checks for the fixed-width incidence network

Use a single template containing the incidences for both choices of literal sign, empty
slots, and all boundary cases. Its potential incidences are the active positions of a
cell with a literal and a right neighbor. All other cases use subsets of these positions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

/-- Translation from this cell to the indicated cell, in the integer drawing. -/
@[expose] public def offset (k : Fin 3) : Grid.Point :=
  if k = 0 then (0, 0) else if k = 1 then (1080, 0) else (0, -1080)

/-- The clause endpoint, in coordinates relative to the variable's cell. -/
@[expose] public def tip (c : Row) (j : Fin 3) : Grid.Point :=
  clausePoint c - offset (target c j).1

set_option maxHeartbeats 4000000 in
-- The full signed and boundary table has a fixed number of entries.
/-- Each enabled position occurs in the full template. An east or south incidence requires
the corresponding neighbor, and a variable outside this cell uses a fixed ray for this wire. -/
public theorem enabled : ∀ (hit pos east south first : Bool) (c : Row) (j : Fin 3) (b : Bool),
    j ≤ last hit east c → forbid hit pos east south first c j = some b →
    j ≤ last true true c ∧ ((target c j).1 = 1 → east) ∧ ((target c j).1 = 2 → south) ∧
    ∀ flag : Bool, ((target c j).1 = 0 → flag = pos) →
      ray flag (target c j).2 (slot c j, b) = tip c j - variablePoint (target c j).2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- This compares every pair of potential incidences.
/-- Within one template, the variable number and pair determine the clause and position,
including positions on seams reaching the same variable number in a neighboring cell. -/
public theorem key_unique : ∀ (c d : Row) (j k : Fin 3),
    j ≤ last true true c → k ≤ last true true d →
    (target c j).2 = (target d k).2 → slot c j = slot d k → c = d ∧ j = k := by
  decide +kernel

/-- Potential positions of a single clause refer to distinct variable numbers. -/
public theorem row_unique : ∀ (c : Row) (j k : Fin 3),
    j ≤ last true true c → k ≤ last true true c → (target c j).2 = (target c k).2 → j = k := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Check each sign and each choice of a chord and another ray.
/-- The rays at each variable have the required cyclic order for either sign. -/
public theorem ordered : ∀ pos x, Board.Ordered (ray pos x) := by
  unfold Board.Ordered
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
