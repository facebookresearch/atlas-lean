/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesDefs
import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesHardness
import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES is NP-complete

This module proves `maximumLikelihoodDecodingOfReedSolomonCodes_npComplete`: MAXIMUM-LIKELIHOOD
DECODING OF REED-SOLOMON CODES is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

/-- **MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES is NP-complete.** The decision problem
MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES belongs to NP, and every decision problem $L$
in NP has a polynomial-time many-one reduction to it.

It follows from `maximumLikelihoodDecodingOfReedSolomonCodes_mem_NP` and
`satDec_polyManyOneRed_maximumLikelihoodDecodingOfReedSolomonCodes`, both in the namespace
`MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `maximum-likelihood-decoding-of-reed-solo-4.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/`
(subfolder `maximum-likelihood-decoding-of-reed-solomon-code/`), which credits Guruswami and
Vardy (2005) (not read; unverified). -/
public theorem maximumLikelihoodDecodingOfReedSolomonCodes_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
      maximumLikelihoodDecodingOfReedSolomonCodesDec :=
  ⟨maximumLikelihoodDecodingOfReedSolomonCodes_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumLikelihoodDecodingOfReedSolomonCodes⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes
