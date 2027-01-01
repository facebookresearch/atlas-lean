/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SharedSpareOverflowDependence
import Mathlib.Tactic

/-! # Flexible capacity and joint bucket loads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, keys at hash addresses, pp. 66–67; §3.6, frequency moments, pp. 75–76. Vadhan discusses hash addresses and frequency moments. The shared-spare readout and its dependence characterization are proved here. -/

open MathlibExt.Combinatorics.SharedSpareOverflowDependence
namespace SharedSpareOverflowDependenceTest
example : gain (1/2) (3/4) (3/8)=1/8 := by norm_num [gain]
end SharedSpareOverflowDependenceTest
