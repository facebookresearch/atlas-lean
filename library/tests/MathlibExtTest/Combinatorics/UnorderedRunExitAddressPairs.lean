/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnorderedRunExitAddressPairs
import Mathlib.Tactic

/-! # Anonymous run exits on an address graph

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static address hashing, p. 67. Vadhan uses collisions in a static address table. The unlabelled run-exit measurements and global ambiguity classification are derived here. -/

namespace UnorderedRunExitAddressPairsTest
open MathlibExt.Combinatorics.UnorderedRunExitAddressPairs

example : readout (1/3) (1/2) 6 1 2=49/36 := by norm_num [readout]

end UnorderedRunExitAddressPairsTest
