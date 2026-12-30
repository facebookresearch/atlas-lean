/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TrianglesAboveTuranThreshold

/-! # The largest admissible excess at even and odd orders -/

open MathlibExt.GraphTheory.TrianglesAboveTuranThresholdErdosProblem1010Wanted

example (G : SimpleGraph (Fin 6)) (hm : G.edgeSet.ncard = 11) :
    6 ≤ (G.cliqueSet 3).ncard :=
  trianglesAboveTuranThreshold_holds 6 2 (by decide) G hm

example (G : SimpleGraph (Fin 7)) (hm : G.edgeSet.ncard = 14) :
    6 ≤ (G.cliqueSet 3).ncard :=
  trianglesAboveTuranThreshold_holds 7 2 (by decide) G hm
