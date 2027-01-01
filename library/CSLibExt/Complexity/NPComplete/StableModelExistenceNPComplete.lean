/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
import CSLibExt.Complexity.NPComplete.StableModelExistenceMemNP
import CSLibExt.Complexity.NPComplete.StableModelExistenceSatDecPolyManyOneRedStableModelExistence
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STABLE MODEL EXISTENCE is NP-complete

This module proves `stableModelExistence_npComplete`: STABLE MODEL EXISTENCE is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

set_option linter.style.longLine false in
/-- **STABLE MODEL EXISTENCE is NP-complete.** The decision problem STABLE MODEL EXISTENCE belongs
to NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/satisfiability/stable-model-existence/stable-model-existence-np-complete.md`,
which gives no full reference (no DOI or public link) for its second source and credits
[W. Marek and M. Truszczyński, *Autoepistemic logic*][marek1991autoepistemic]
(not read; unverified), and M. Gelfond and V. Lifschitz, *The stable model semantics for logic
programming*, Logic Programming: Proceedings of the Fifth International Conference and Symposium
(ICLP/SLP 1988), MIT Press, 1070–1080 (not read; unverified). -/
public theorem stableModelExistence_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete stableModelExistenceDec :=
  ⟨stableModelExistence_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_stableModelExistence⟩

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
