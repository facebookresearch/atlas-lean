/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ResourceConstrainedScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of RESOURCE CONSTRAINED SCHEDULING -/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

-- The statement, with its exact type.
example : Cslib.Complexity.NPComplete resourceConstrainedSchedulingDec :=
  resourceConstrainedScheduling_npComplete

-- Unfolded, it is membership in NP and a reduction from every decision problem in NP.
example :
    resourceConstrainedSchedulingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L resourceConstrainedSchedulingDec :=
  resourceConstrainedScheduling_npComplete

-- SAT, which belongs to NP, reduces to it.
example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec resourceConstrainedSchedulingDec :=
  resourceConstrainedScheduling_npComplete.npHard _
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
