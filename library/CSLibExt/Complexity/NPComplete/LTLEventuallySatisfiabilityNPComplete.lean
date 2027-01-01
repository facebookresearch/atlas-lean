/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityHardness
import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityLtlEventuallySatisfiabilityMemNP

/-!
# SATISFIABILITY OF LTL WITH EVENTUALLY ONLY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

/-- **SATISFIABILITY OF LTL WITH EVENTUALLY ONLY is NP-complete.** Satisfiability over infinite
words for LTL with eventually as the only temporal operator belongs to NP. Every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: A. P. Sistla and E. M. Clarke, "The complexity of propositional linear temporal logics",
Journal of the ACM 32 (1985), 733-749, doi:10.1145/3828.3837, Theorem 3.5 (ii). -/
public theorem ltlEventuallySatisfiability_npComplete :
    Cslib.Complexity.NPComplete ltlEventuallySatisfiabilityDec :=
  Cslib.Complexity.NPComplete.mk ltlEventuallySatisfiability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_ltlEventuallySatisfiability)

end MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability
