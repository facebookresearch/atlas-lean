/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationDefs
import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationMemNP
import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationSatDecPolyManyOneRedSideEffectFreeDeletionPropagation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SIDE-EFFECT-FREE DELETION PROPAGATION is NP-complete

This module proves `sideEffectFreeDeletionPropagation_npComplete`: SIDE-EFFECT-FREE DELETION
PROPAGATION for the project-join view $\Pi_{A,C}(R_1 \bowtie R_2)$ is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation

set_option linter.style.longLine false in
/-- **SIDE-EFFECT-FREE DELETION PROPAGATION (project-join view) is NP-complete.** The decision
problem SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view
$\Pi_{A,C}(R_1 \bowtie R_2)$ belongs to NP, and every decision problem $L$ in NP has a
polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/databases-and-concurrency/side-effect-free-deletion-propagation/side-effect-free-deletion-propagation-np.md`,
which credits [P. Buneman, S. Khanna and W.-C. Tan, *On propagation of deletions and annotations
through views* (Section 2.1.1, Theorem 2.1 (NP-hardness))][buneman2002propagation]
(not read; unverified). -/
public theorem sideEffectFreeDeletionPropagation_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
      sideEffectFreeDeletionPropagationDec :=
  ⟨sideEffectFreeDeletionPropagation_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_sideEffectFreeDeletionPropagation⟩

end MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation
