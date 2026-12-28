/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnorderedRunExitAddressPairs
import Mathlib.Tactic

/-!
# Tests for anonymous run exits on an address graph

## References

* [S. P. Vadhan, *Pseudorandomness* (§3.5.3, p. 67)][vadhan2012pseudorandomness]
-/

namespace UnorderedRunExitAddressPairsTest
open MathlibExt.Combinatorics.UnorderedRunExitAddressPairs

example : readout (1/3) (1/2) 6 1 2=49/36 := by norm_num [readout]

end UnorderedRunExitAddressPairsTest
