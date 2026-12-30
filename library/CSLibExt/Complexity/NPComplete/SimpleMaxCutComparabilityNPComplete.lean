/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutComparabilityMemNP
import CSLibExt.Complexity.NPComplete.SimpleMaxCutComparability
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM CUT ON COMPARABILITY GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability

/-- **MAXIMUM CUT ON COMPARABILITY GRAPHS is NP-complete.** The following problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction: given a
comparability graph and a positive integer `K`, can the vertices be split into two sets with at
least `K` edges between them?

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, comment, the problem restricted
here. R. V. Pocai, "The complexity of SIMPLE MAX-CUT on comparability graphs", Electronic Notes in
Discrete Mathematics 55 (2016), 161-164, doi:10.1016/j.endm.2016.10.040, Theorem 2.3. C. M. H. de
Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century",
Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021. -/
public theorem simpleMaxCutComparability_npComplete :
    Cslib.Complexity.NPComplete simpleMaxCutComparabilityDec :=
  Cslib.Complexity.NPComplete.mk simpleMaxCutComparability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_simpleMaxCutComparability)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability
