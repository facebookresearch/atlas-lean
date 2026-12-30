/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundHardness
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for SAT reducing to resource constrained scheduling with precedence
-/

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound

-- Together with membership in NP, the reduction gives NP-completeness of the same problem.
example : NPComplete resourceConstrainedSchedulingPrecedenceZeroOrBoundDec :=
  .mk resourceConstrainedSchedulingPrecedenceZeroOrBound_mem_NP
    (.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_resourceConstrainedSchedulingPrecedenceZeroOrBound)

-- One polynomial-time map accepts exactly the satisfiable formulas and rejects malformed input.
private theorem accepts : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, resourceConstrainedSchedulingPrecedenceZeroOrBoundDec (f (encodeCNF φ)) = true ↔
      CNFSat φ) ∧ resourceConstrainedSchedulingPrecedenceZeroOrBoundDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_resourceConstrainedSchedulingPrecedenceZeroOrBound
  exact ⟨f, hf, fun φ => by rw [← h, DenseSAT.ToBinary.satDec_encodeCNF],
    (h []).symm.trans (DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl)⟩

-- The formula without clauses is accepted, and a formula with an empty clause is rejected. The
-- last two formulas differ in one variable.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    resourceConstrainedSchedulingPrecedenceZeroOrBoundDec (f (encodeCNF [])) = true ∧
    resourceConstrainedSchedulingPrecedenceZeroOrBoundDec (f (encodeCNF [[]])) = false ∧
    resourceConstrainedSchedulingPrecedenceZeroOrBoundDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    resourceConstrainedSchedulingPrecedenceZeroOrBoundDec
      (f (encodeCNF [[(0, true), (0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, h, -⟩ := accepts
  refine ⟨f, hf, (h _).mpr ⟨fun _ => true, by simp⟩, ?_,
    (h _).mpr ⟨fun x => decide (x = 1), by simp⟩, ?_⟩ <;>
  · rw [← Bool.not_eq_true, h]
    rintro ⟨v, hv⟩
    simp at hv
