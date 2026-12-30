/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.RuralPostmanDefs
import CSLibExt.Complexity.NPComplete.RuralPostman
import CSLibExt.Complexity.NPComplete.RuralPostmanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# RURAL POSTMAN is NP-complete

This module proves `ruralPostman_npComplete`: RURAL POSTMAN is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostman

/-- **RURAL POSTMAN is NP-complete.** The RURAL POSTMAN decision problem lies in NP, and every
decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/network-design-and-routing/`
`rural-postman-problem/rural-postman-np-complete.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (problem [ND27] RURAL POSTMAN)][garey1979computers] (not read; unverified),
and [J. K. Lenstra and A. H. G. Rinnooy Kan, *On general routing problems* (Theorem,
pp. 273–280)][lenstra1976general] (not read; unverified). -/
public theorem ruralPostman_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete ruralPostmanDec :=
  ⟨ruralPostman_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_ruralPostman⟩

end MetaMathlibExt.Complexity.NPComplete.RuralPostman
