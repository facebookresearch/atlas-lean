/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of MINIMUM LENGTH GENERATOR SEQUENCE -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumLengthGeneratorSequenceNPComplete

open MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    minimumLengthGeneratorSequenceDec :=
  minimumLengthGeneratorSequence_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete minimumLengthGeneratorSequenceDec :=
  minimumLengthGeneratorSequence_npComplete

-- Membership in NP and NP-hardness.
example : minimumLengthGeneratorSequenceDec ∈ Cslib.Complexity.NP :=
  minimumLengthGeneratorSequence_npComplete.1

example : Cslib.Complexity.NPHard minimumLengthGeneratorSequenceDec :=
  minimumLengthGeneratorSequence_npComplete.2

-- SAT reduces to the problem through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    minimumLengthGeneratorSequenceDec :=
  minimumLengthGeneratorSequence_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinimumLengthGeneratorSequenceNPComplete
