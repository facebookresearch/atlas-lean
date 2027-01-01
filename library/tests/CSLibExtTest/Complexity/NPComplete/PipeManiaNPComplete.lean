/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeManiaNPComplete
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsExactCoverBy3SetsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

/-- The two conclusions give NP-completeness for the canonical decision problem. -/
example : Cslib.Complexity.NPComplete pipeManiaDec := pipeMania_npComplete

/-- In particular the reduction goes from EXACT COVER BY 3-SETS to PIPE MANIA. -/
example : Cslib.CookLevin.PolyManyOneRed ExactCoverBy3Sets.exactCoverBy3SetsDec pipeManiaDec :=
  pipeMania_npComplete.2 _ ExactCoverBy3Sets.exactCoverBy3Sets_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PipeMania
