/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SyntenicDistanceHardness
import CSLibExt.Complexity.NPComplete.SyntenicDistanceMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace CSLibExtTest.Complexity.NPComplete.SyntenicDistanceHardness

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.SyntenicDistance

-- Transfer hardness for arbitrary NP languages through binary SAT.
example : NPHard syntenicDistanceDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_syntenicDistance

-- With membership in NP, SYNTENIC DISTANCE is NP-complete.
example : NPComplete syntenicDistanceDec :=
  NPComplete.mk syntenicDistance_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_syntenicDistance)

end CSLibExtTest.Complexity.NPComplete.SyntenicDistanceHardness
