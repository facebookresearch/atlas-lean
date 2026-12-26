/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Certificate

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Rooted

-- An empty terminal list accepts the single root loop. A nonempty self-parent
-- away from the root cannot be justified at its own rank.
example : RectilinearSteinerTreeFeasible ([], 1) := by
  apply cert_sound (r := 0) (c := [0])
  simp [accepts, Cslib.Complexity.PolynomialEncoding.ListChecks.chainTo_def,
    step, len, rectilinear]

example (z : Code) (hz : z ≠ 0) : accepts ([], 1) 0 [(((z, z), 0), 0)] = false := by
  simp [accepts, hz]
