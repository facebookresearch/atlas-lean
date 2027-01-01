/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceHardness
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource: hardness tests

The reduction from SAT transfers NP-hardness, and with membership in NP it gives NP-completeness.
Its outputs keep the answers of a satisfiable formula, of an unsatisfiable formula and of a bit
string that encodes no formula.
-/

namespace CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource

private theorem hard : NPHard resourceConstrainedSchedulingChainsUnitResourceDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_resourceConstrainedSchedulingChainsUnitResource

-- Membership in NP and hardness.
example : NPComplete resourceConstrainedSchedulingChainsUnitResourceDec :=
  NPComplete.mk resourceConstrainedSchedulingChainsUnitResource_mem_NP hard

-- One map sends the empty formula to a yes-instance, and both the formula with one empty clause
-- and the empty bit string, which encodes no formula, to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    resourceConstrainedSchedulingChainsUnitResourceDec (f (encodeCNF [])) = true ∧
    resourceConstrainedSchedulingChainsUnitResourceDec (f (encodeCNF [[]])) = false ∧
    resourceConstrainedSchedulingChainsUnitResourceDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_resourceConstrainedSchedulingChainsUnitResource
  refine ⟨f, hf, (h _).symm.trans ?_, (h _).symm.trans ?_, (h _).symm.trans ?_⟩
  · simp only [satDec, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    exact ⟨[], rfl, fun _ => false, by simp⟩
  · simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  · simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he

end CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceHardness
