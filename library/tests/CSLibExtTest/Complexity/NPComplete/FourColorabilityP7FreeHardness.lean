/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.FourColorabilityP7FreeHardness
import CSLibExt.Computability.Complexity.Basic

/-!
# Tests for the reduction from SAT to 4-COLORABILITY OF P7-FREE GRAPHS

The public theorem gives NP-hardness, and the reduction sends an undecodable input to a no-instance.
The instances of one edge, of one loop and of no edge at all have the expected answers. The graph of
a clause system contains an induced path on six vertices, so the bound seven cannot be lowered.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free

open Cslib.Complexity.Karp SimpleGraph
open GraphColoring (Graph)

example : Cslib.Complexity.NPHard fourColorabilityP7FreeDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_fourColorabilityP7Free

-- The empty bit string encodes no formula, so its image is a no-instance.
example : ∃ f : List Bool → List Bool,
    ComplexityTheory.IsPolyTime f ∧ fourColorabilityP7FreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_fourColorabilityP7Free
  exact ⟨f, hf, by rw [← h, satDec_eq_col3Dec_reduceCol]; exact col3Dec_noCol⟩

-- One edge between two vertices.
example : (Graph (output (fun _ => (0, 1)) (fun i => decide (i = 0)) 2)).Colorable 4 :=
  (output_colorable (by simp)).2 ⟨fun u => if u = 0 then 0 else 1, by simp⟩

-- One loop. The instance is still well formed.
example : WellFormed (output (fun _ => (0, 0)) (fun i => decide (i = 0)) 1) ∧
    ¬ (Graph (output (fun _ => (0, 0)) (fun i => decide (i = 0)) 1)).Colorable 4 :=
  ⟨output_wellFormed _ _ _, by rw [output_colorable (by simp)]; simp⟩

-- The same ends, but past the end of the edge list, do not matter.
example : (Graph (output (fun _ => (0, 0)) (fun _ => false) 1)).Colorable 4 :=
  (output_colorable (by simp)).2 ⟨fun _ => 0, by simp⟩

-- The second edge of an encoded list, and no third one.
example : ends (BitstringEncoding.bitEncode [((0, 1) : ℕ × ℕ), (5, 2)]) 1 = (5, 2) ∧
    present (BitstringEncoding.bitEncode [((0, 1) : ℕ × ℕ), (5, 2)]) 1 = true ∧
    present (BitstringEncoding.bitEncode [((0, 1) : ℕ × ℕ), (5, 2)]) 2 = false := by
  decide

-- The cycle of a clause contains an induced path on six vertices.
example (lit : Unit → Fin 3 → Unit × Bool) : (pathGraph 6).IsIndContained (gadgetGraph lit) := by
  have h : ∀ r s : Fin 6, r ≠ s ∧ (s.castSucc = r.castSucc + 1 ∨ r.castSucc = s.castSucc + 1) ↔
      (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by decide
  exact ⟨⟨⟨fun r => .inr ((), r.castSucc), fun r s h => by simpa using h⟩, fun {r s} => by
    rw [pathGraph_adj, ← h, gadgetGraph, fromRel_adj]
    change _ ∧ (() = () ∧ s.castSucc = r.castSucc + 1 ∨ () = () ∧ r.castSucc = s.castSucc + 1) ↔ _
    simp⟩⟩

end MetaMathlibExt.Complexity.NPComplete.FourColorabilityP7Free
