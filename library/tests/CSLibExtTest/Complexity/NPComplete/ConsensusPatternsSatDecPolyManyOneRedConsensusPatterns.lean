/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConsensusPatternsSatDecPolyManyOneRedConsensusPatterns

/-!
# Consensus patterns encoding checks

An encoded instance is accepted exactly when it is well formed and feasible.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsensusPatternsSatDecPolyManyOneRedConsensusPatterns

open MetaMathlibExt.Complexity.NPComplete.ConsensusPatterns
open MetaMathlibExt.Complexity.NPComplete.ClosestSubstring (ClosestSubstringInstance)
open MetaMathlibExt.BitstringEncoding (bitEncode)

example (i : ClosestSubstringInstance) :
    consensusPatternsDec (bitEncode i) = true ↔ WellFormed i ∧ ConsensusPatternsFeasible i := by
  simp [consensusPatternsDec]

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec consensusPatternsDec :=
  satDec_polyManyOneRed_consensusPatterns

end CSLibExtTest.Complexity.NPComplete.ConsensusPatternsSatDecPolyManyOneRedConsensusPatterns
