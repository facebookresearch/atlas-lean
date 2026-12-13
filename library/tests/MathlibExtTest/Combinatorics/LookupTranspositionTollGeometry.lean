/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LookupTranspositionTollGeometry
import Mathlib.Tactic

/-! # Access-weighted transposition bills in an address directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static address hashing, p. 67. Vadhan describes a static address table. The ordered lookup cost and its two-toll inverse are derived here. -/

namespace LookupTranspositionTollGeometryTest
open MathlibExt.Combinatorics.LookupTranspositionTollGeometry

example : bills 0 2 (1/2) (1/4) 3 1=(1/2,7/2) := by norm_num [bills]

end LookupTranspositionTollGeometryTest
