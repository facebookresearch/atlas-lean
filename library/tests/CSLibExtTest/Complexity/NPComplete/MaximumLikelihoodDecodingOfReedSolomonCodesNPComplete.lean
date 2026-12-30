/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesNPComplete

open MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    maximumLikelihoodDecodingOfReedSolomonCodesDec :=
  maximumLikelihoodDecodingOfReedSolomonCodes_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete maximumLikelihoodDecodingOfReedSolomonCodesDec :=
  maximumLikelihoodDecodingOfReedSolomonCodes_npComplete

-- Membership in NP and NP-hardness.
example : maximumLikelihoodDecodingOfReedSolomonCodesDec ∈ Cslib.Complexity.NP :=
  maximumLikelihoodDecodingOfReedSolomonCodes_npComplete.1

example : Cslib.Complexity.NPHard maximumLikelihoodDecodingOfReedSolomonCodesDec :=
  maximumLikelihoodDecodingOfReedSolomonCodes_npComplete.2

-- SAT reduces to the problem through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    maximumLikelihoodDecodingOfReedSolomonCodesDec :=
  maximumLikelihoodDecodingOfReedSolomonCodes_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesNPComplete
