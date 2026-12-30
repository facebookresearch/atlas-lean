/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DisjointSecantOffsetErasureCode
import Mathlib.Tactic

/-! # Independent local baselines on disjoint evaluation windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation codes over finite fields. The real disjoint-window channel with arbitrary per-bank additive errors is studied here. -/

namespace DisjointSecantOffsetErasureCodeTest
open MathlibExt.InformationTheory.DisjointSecantOffsetErasureCode

example : change (fun j : Fin 2 ↦ if j=0 then 3 else 2) 1 2=9 := by
  norm_num [change,Fin.sum_univ_two]

end DisjointSecantOffsetErasureCodeTest
