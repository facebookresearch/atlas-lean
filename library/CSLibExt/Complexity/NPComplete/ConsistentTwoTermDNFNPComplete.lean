/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFHardness
import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFMemNP

/-!
# CONSISTENT 2-TERM DNF is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF

/-- **CONSISTENT 2-TERM DNF is NP-complete.** Deciding whether a DNF with at most two terms fits
all the positive and negative examples belongs to NP. Every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: L. Pitt and L. G. Valiant, "Computational limitations on learning from examples",
Journal of the ACM 35(4) (1988), 965-984, doi:10.1145/48014.63140. S. Ghoshal and R. Saket,
"Hardness of learning DNFs using halfspaces", arXiv:1911.06358 (Section 1). -/
public theorem consistentTwoTermDNF_npComplete :
    Cslib.Complexity.NPComplete consistentTwoTermDNFDec :=
  Cslib.Complexity.NPComplete.mk consistentTwoTermDNF_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_consistentTwoTermDNF)

end MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF
