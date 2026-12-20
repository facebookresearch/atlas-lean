/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VertexReliability
meta import MathlibExt.Complexity.VertexReliability

open ComplexityTheory.VertexReliability

-- A diamond has two routes sharing endpoints. Both endpoints and at least one middle
-- vertex must survive: three masks, not four paths counted with multiplicity.
private def diamond (i j : Fin 4) : Bool :=
  (i == 0 && (j == 1 || j == 2)) || ((i == 1 || i == 2) && j == 3)

#guard count diamond 0 3 [0,1,2,3] = 3
#guard count diamond 0 3 [3,2,1,0] = 3
#guard count diamond 3 0 [0,1,2,3] = 0
-- Reflexive reachability still requires the one terminal to survive, not all four.
#guard count diamond 2 2 [0,1,2,3] = 8

-- Under the edge-failure interpretation a single edge would work half the time.
-- With two fallible endpoints exactly one of four vertex masks works.
private def arrow (i j : Fin 2) : Bool := i == 0 && j == 1
#guard count arrow 0 1 [0,1] = 1
