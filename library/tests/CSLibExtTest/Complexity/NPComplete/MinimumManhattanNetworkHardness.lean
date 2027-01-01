/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Backward
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Forward
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkHardness
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to MINIMUM MANHATTAN NETWORK

The public theorem, what it gives together with membership in NP, entries of the gadget tables, the
instance built from the empty formula, and the answers for the instances built from a satisfiable
and from an unsatisfiable formula.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork

open Internal MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat
  (MonotoneThreeSatInstance MonotoneThreeSatFeasible)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumManhattanNetworkDec :=
  satDec_polyManyOneRed_minimumManhattanNetwork

-- Together with membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete minimumManhattanNetworkDec :=
  ⟨minimumManhattanNetwork_mem_NP, .of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_minimumManhattanNetwork⟩

-- A CLAUSE is dearer for exactly one assignment of its strips on the left, right and top.
example : (Gadget.cost Gadget.clause [false, true, false], Gadget.cost Gadget.clause
    [true, true, false], Gadget.cost Gadget.clause [false, false, false]) = (100, 90, 90) := by
  decide

-- The second forms of TURN and ADAPTOR have the entries of the first forms for the opposite values.
example : ∀ a b, Gadget.localLength Gadget.turnB [a, b] = Gadget.localLength Gadget.turnA [!a, !b] ∧
    Gadget.localLength Gadget.adaptorB [a, b] = Gadget.localLength Gadget.adaptorA [!a, !b] := by
  decide

-- The empty formula gives the corners of the box and the length of its sides.
example : Layout.build (0, []) =
    ([((0, 0), (0, 0)), ((200, 0), (0, 0)), ((0, 0), (300, 0)), ((200, 0), (300, 0)),
      ((0, 0), (0, 0)), ((0, 0), (300, 0)), ((200, 0), (0, 0)), ((200, 0), (300, 0))], 1000) := by
  decide

private theorem dec_build {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    minimumManhattanNetworkDec (bitEncode (Layout.build i)) = true ↔
      MonotoneThreeSatFeasible i := by
  simp only [minimumManhattanNetworkDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => Layout.feasible_of_build hw h.2, Layout.build_feasible hw⟩

-- One clause with a positive variable is satisfiable, and its instance is accepted.
example : minimumManhattanNetworkDec
    (bitEncode (Layout.build (1, [[(0, true), (0, true), (0, true)]]))) = true := by
  refine (dec_build (by unfold MonotoneThreeSat.WellFormed; decide)).mpr ⟨[true], rfl, ?_⟩
  simp

-- With the clause of the negated variable it is unsatisfiable, and its instance is rejected.
example : minimumManhattanNetworkDec (bitEncode (Layout.build
    (1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]))) = false := by
  rw [← Bool.not_eq_true, dec_build (by unfold MonotoneThreeSat.WellFormed; decide)]
  rintro ⟨a, -, h⟩
  have h₁ := h [(0, true), (0, true), (0, true)] (by simp)
  have h₂ := h [(0, false), (0, false), (0, false)] (by simp)
  simp at h₁ h₂
  exact Bool.false_ne_true (h₂.symm.trans h₁)

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork
