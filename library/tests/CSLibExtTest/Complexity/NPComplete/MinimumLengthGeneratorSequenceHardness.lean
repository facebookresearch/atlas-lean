/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

open Cslib.Complexity

-- The reduction transfers hardness without assuming a verifier for the target.
example : NPHard minimumLengthGeneratorSequenceDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minimumLengthGeneratorSequence

end MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence
