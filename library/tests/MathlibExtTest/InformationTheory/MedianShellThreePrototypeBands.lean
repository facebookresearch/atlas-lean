/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MedianShellThreePrototypeBands
import Mathlib.Tactic

/-!
# Parity bands for three Hamming budgets on a median shell (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§5.1, Definition 5.2, p. 133)][vadhan2012pseudorandomness]
-/

namespace MedianShellThreePrototypeBandsTest
open MathlibExt.InformationTheory.MedianShellThreePrototypeBands

example : ¬shell 2 2 2 3 2 := by rintro ⟨x,y,z,h⟩; omega

end MedianShellThreePrototypeBandsTest
