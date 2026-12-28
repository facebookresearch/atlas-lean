/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SpliceInteriorSkewAnchors
import Mathlib.Tactic

/-!
# Centered records of a random word boundary (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§5.1, Definition 5.2, p. 133)][vadhan2012pseudorandomness]
-/

namespace SpliceInteriorSkewAnchorsTest
open MathlibExt.InformationTheory.SpliceInteriorSkewAnchors

example : records (1/4) (1/3) (1/2) (-2) 3 4=(-1,-1) := by norm_num [records]

end SpliceInteriorSkewAnchorsTest
