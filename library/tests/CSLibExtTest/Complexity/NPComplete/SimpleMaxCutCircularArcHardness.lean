/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.Emit
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to interval cuts -/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCircularArcHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc Gadget

-- Two coincident intervals and a third touching them only at their right endpoint.
example : edges [(0, 2), (0, 2), (2, 3), (4, 4)] = [(0, 1), (0, 2), (1, 2)] := by decide

-- With both vertices selected, an active triangle loses two crossings.
example : let s := fun i : ℕ => decide (i ≠ 1)
    signalScore (links 2 (fun _ _ => false)) s = baseline 2 + 2 ∧
    signalScore (links 2 (fun i j => decide (i < j))) s = baseline 2 := by decide

-- The smallest graph still has a link between the anchors.
example : links 0 (fun _ _ => false) = [(0, 1)] := by decide

-- Read both possible adjacency masks for two vertices.
example : lookupEdge (Cslib.Complexity.Karp.encodeKG 2 2 [true]) 0 1 = true ∧
    lookupEdge (Cslib.Complexity.Karp.encodeKG 2 2 [false]) 0 1 = false := by decide

-- The empty formula, an empty clause, and a malformed input have different roles.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simpleMaxCutCircularArcDec (f (encodeCNF [])) = true ∧
    simpleMaxCutCircularArcDec (f (encodeCNF [[]])) = false ∧
    simpleMaxCutCircularArcDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_simpleMaxCutCircularArc
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCircularArcHardness
