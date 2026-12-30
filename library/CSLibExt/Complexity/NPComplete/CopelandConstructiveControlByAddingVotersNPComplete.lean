/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersHardness
import CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersMemNP

/-!
# NP-completeness of Copeland constructive control by adding voters
-/

namespace MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters

/-- For every fixed rational tie value `α` with `0 ≤ α ≤ 1`, COPELAND^α CONSTRUCTIVE CONTROL BY
ADDING VOTERS is NP-complete in the unique-winner model.

Source: P. Faliszewski, E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, "Llull and Copeland
voting computationally resist bribery and constructive control", Journal of Artificial
Intelligence Research 35 (2009), 275-341, doi:10.1613/jair.2697 (Definition 2.1; problem E-CCAV,
Section 2.3; Theorem 4.17). -/
public theorem copelandConstructiveControlByAddingVoters_npComplete (α : ℚ)
    (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    Cslib.Complexity.NPComplete (copelandConstructiveControlByAddingVotersDec α) :=
  Cslib.Complexity.NPComplete.mk
    (copelandConstructiveControlByAddingVoters_mem_NP α h₀)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_copelandConstructiveControlByAddingVoters α h₀ h₁))

end MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters
