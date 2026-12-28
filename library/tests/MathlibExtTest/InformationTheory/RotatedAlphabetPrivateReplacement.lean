/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RotatedAlphabetPrivateReplacement
import Mathlib.Tactic

/-!
# Common symbol rotations and private replacements (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§5.1, Definition 5.2, p. 133)][vadhan2012pseudorandomness]
-/

namespace RotatedAlphabetPrivateReplacementTest
open MathlibExt.InformationTheory.RotatedAlphabetPrivateReplacement

example : agree (1/3) (1/2) (3/4) true false=5/24 := by norm_num [agree]

end RotatedAlphabetPrivateReplacementTest
