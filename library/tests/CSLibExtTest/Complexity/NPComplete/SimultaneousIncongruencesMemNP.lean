/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimultaneousIncongruencesHardness
import all CSLibExt.Complexity.NPComplete.SimultaneousIncongruencesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # Tests for the membership of SIMULTANEOUS INCONGRUENCES in NP -/

namespace CSLibExtTest.Complexity.NPComplete.SimultaneousIncongruencesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences

/-- The public membership theorem has the required type. -/
example : simultaneousIncongruencesDec ∈ Cslib.Complexity.NP :=
  simultaneousIncongruences_mem_NP

/-- With the reduction from SAT, SIMULTANEOUS INCONGRUENCES is NP-complete. -/
example : Cslib.Complexity.NPComplete simultaneousIncongruencesDec :=
  Cslib.Complexity.NPComplete.mk simultaneousIncongruences_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_simultaneousIncongruences)

/-! ### The verifier on encoded instances and certificates -/

-- The single incongruence `x ≢ 1 (mod 2)` is met by the certificate `0`.
example : verifier (bitEncode ([(1, 2)] : SimultaneousIncongruencesInstance),
    bitEncode (0 : ℕ)) = true := by
  decide +kernel

-- The certificate `1` is congruent to `1` modulo `2`, so it fails.
example : verifier (bitEncode ([(1, 2)] : SimultaneousIncongruencesInstance),
    bitEncode (1 : ℕ)) = false := by
  decide +kernel

-- A pair with `a = 0` is not well formed, so even the certificate `1`, which avoids `0` modulo
-- `2`, fails.
example : verifier (bitEncode ([(0, 2)] : SimultaneousIncongruencesInstance),
    bitEncode (1 : ℕ)) = false := by
  decide +kernel

-- A pair with `a > b` is not well formed, so even the certificate `0`, which avoids `3` modulo
-- `2`, fails.
example : verifier (bitEncode ([(3, 2)] : SimultaneousIncongruencesInstance),
    bitEncode (0 : ℕ)) = false := by
  decide +kernel

-- A bit string that decodes to no instance fails.
example : verifier ([true], bitEncode (0 : ℕ)) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.SimultaneousIncongruencesMemNP
