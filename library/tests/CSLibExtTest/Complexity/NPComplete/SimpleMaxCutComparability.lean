/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutComparability
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Basic

/-!
# Completeness of SIMPLE MAX CUT on comparability graphs

The SAT reduction and the existing membership theorem imply NP-completeness.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutComparability

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability

example : NPComplete simpleMaxCutComparabilityDec := by
  refine ⟨simpleMaxCutComparability_mem_NP, fun L hL => ?_⟩
  exact (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL).trans
    satDec_polyManyOneRed_simpleMaxCutComparability

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutComparability
