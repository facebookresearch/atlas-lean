/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DoubleQuotaBipartiteCutKernel
import Mathlib.Tactic

/-! # Null directions of double-quota bipartite cut contrasts

Vadhan compares random cut scores. These contrasts are observed only on prescribed slices in two
vertex banks, not under independent fair signs.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.3.4, cuts, pp.
31–32)][vadhan2012pseudorandomness]. -/

namespace DoubleQuotaBipartiteCutKernelTest
open MathlibExt.Combinatorics.DoubleQuotaBipartiteCutKernel

example : contrast (fun i j : Bool ↦ if i && j then 3 else 1) {true} {false} = -2 := by
  norm_num [contrast,Fintype.sum_bool]

end DoubleQuotaBipartiteCutKernelTest
