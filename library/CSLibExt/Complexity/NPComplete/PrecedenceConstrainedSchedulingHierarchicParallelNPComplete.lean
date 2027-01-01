/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelHardness
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelPrecedenceConstrainedSchedulingHierarchicParallelMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PRECEDENCE CONSTRAINED SCHEDULING ON HIERARCHIC PARALLEL ORDERS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel

/-- **PRECEDENCE CONSTRAINED SCHEDULING ON HIERARCHIC PARALLEL ORDERS is NP-complete.** The decision
problem belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction. -/
public theorem precedenceConstrainedSchedulingHierarchicParallel_npComplete :
    Cslib.Complexity.NPComplete precedenceConstrainedSchedulingHierarchicParallelDec :=
  Cslib.Complexity.NPComplete.mk precedenceConstrainedSchedulingHierarchicParallel_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_precedenceConstrainedSchedulingHierarchicParallel)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel
