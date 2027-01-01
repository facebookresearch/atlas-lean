/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DCollapsibilityDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DCollapsibilityHardness
import CSLibExt.Complexity.NPComplete.DCollapsibilityMemNP

/-!
# NP-completeness of d-COLLAPSIBILITY for `d ≥ 4`
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCollapsibility

/-- For each fixed natural number `d ≥ 4`, deciding `d`-collapsibility of a finite simplicial
complex given by the list of all its faces is NP-complete.

Source: M. Tancer, "d-collapsibility is NP-complete for d ≥ 4", Chicago Journal of Theoretical
Computer Science 2010, Article 3, doi:10.4086/cjtcs.2010.003 (Theorem 1.1(ii)). -/
public theorem dCollapsibility_npComplete (d : ℕ) (hd : 4 ≤ d) :
    Cslib.Complexity.NPComplete (dCollapsibilityDec d) :=
  Cslib.Complexity.NPComplete.mk (dCollapsibility_mem_NP d)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_dCollapsibility d hd))

end MetaMathlibExt.Complexity.NPComplete.DCollapsibility
