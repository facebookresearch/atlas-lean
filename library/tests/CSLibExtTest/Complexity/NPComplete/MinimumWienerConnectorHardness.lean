/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
meta import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorHardness

/-!
# Tests for the Wiener connector reduction

The two dummy groups keep the empty graph's instance nontrivial. A repeated edge in reverse
order forbids the same colour twice, whereas a loop imposes no condition. The complete graph
on four vertices makes a well-formed no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumWienerConnector

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector
open Cslib.CookLevin Cslib.Complexity.Karp

#guard (colorInstance 0 []).1 == 8
#guard (colorInstance 0 []).2.2 == ([0, 4], 10)
#guard (colorInstance 0 []).2.1.length == 21

private def repeated := [(0, 1), (1, 0), (0, 0), (0, 1)]

#guard !(colorInstance 2 repeated).2.1.contains (1, 5)
#guard (colorInstance 2 repeated).2.1.contains (1, 6)

example : MinimumWienerConnectorFeasible (colorInstance 2 repeated) := by
  apply (colorInstance_spec (n := 2) (es := repeated) (by decide)).2.mpr
  exact ⟨SimpleGraph.Coloring.mk (fun i => i.castSucc)
    fun h he => h.ne (Fin.castSucc_injective 2 he)⟩

private def completeFour := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

example : minimumWienerConnectorDec (bitEncode (colorInstance 4 completeFour)) = false := by
  have h := colorInstance_spec (n := 4) (es := completeFour) (by decide)
  rw [minimumWienerConnectorDec, bitDecode_bitEncode]
  simp only [decide_eq_false_iff_not, and_iff_right h.1, h.2]
  exact not_colorable_noCol

-- The empty bit string is malformed, not the encoding of the empty conjunction.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    minimumWienerConnectorDec (f []) = false ∧
    minimumWienerConnectorDec (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumWienerConnector
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, hφ, _⟩
    have hl := encodeCNF_length φ
    rw [hφ, List.length_nil] at hl
    omega
  · rw [← h, satDec, ite_eq_left]
    exact ⟨[], rfl, (fun _ => false), by simp⟩

end CSLibExtTest.Complexity.NPComplete.MinimumWienerConnector
