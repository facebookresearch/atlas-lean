/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DualIntensityNeighborOutageInverse
import Mathlib.Tactic

/-! # Overlapping neighborhoods under random right-vertex deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, neighborhoods of bipartite graphs, pp. 81–83. Vadhan describes bipartite neighborhoods and their expansion. The two-intensity inverse from outage covariances is proved here. -/

open MathlibExt.Combinatorics.DualIntensityNeighborOutageInverse
namespace DualIntensityNeighborOutageInverseTest
example : gap (1/2) 2 1=1/8 := by norm_num [gap]
end DualIntensityNeighborOutageInverseTest
