/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsSatDecPolyManyOneRedSimpleMaxCutUndirectedPathGraphs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SIMPLE MAX CUT for undirected path graphs is NP-hard

Every language in NP reduces to SAT, so the reduction from SAT makes SIMPLE MAX CUT for
undirected path graphs NP-hard.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsSatDec

open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs

example : Cslib.Complexity.NPHard simpleMaxCutUndirectedPathGraphsDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_simpleMaxCutUndirectedPathGraphs

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsSatDec
