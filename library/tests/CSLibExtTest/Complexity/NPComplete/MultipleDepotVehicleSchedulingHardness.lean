/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingHardness
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction to MULTIPLE-DEPOT VEHICLE SCHEDULING

Verify the public reduction theorem, its combination with membership in NP to give NP-completeness,
and its behavior on a satisfiable formula, an unsatisfiable formula and a malformed bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleDepotVehicleSchedulingHardness

open Cslib.CookLevin Cslib.Complexity
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling

/-- Combining membership in NP with the reduction from SAT establishes NP-completeness. -/
example : NPComplete multipleDepotVehicleSchedulingDec :=
  ⟨multipleDepotVehicleScheduling_mem_NP,
    NPHard.of_polyManyOneRed Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipleDepotVehicleScheduling⟩

/-- The reduction preserves acceptance on a satisfiable two-clause formula, rejection on a
contradictory pair of unit clauses, and rejection on a truncated bit string. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multipleDepotVehicleSchedulingDec
      (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    multipleDepotVehicleSchedulingDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    multipleDepotVehicleSchedulingDec (f [true, true]) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_multipleDepotVehicleScheduling
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hred, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← hred, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have h0 := ha [(0, true)] (by simp)
    have h1 := ha [(0, false)] (by simp)
    simp only [List.mem_singleton] at h0 h1
    cases e : a 0 <;> simp [e] at h0 h1
  · rw [← hred]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MultipleDepotVehicleSchedulingHardness
