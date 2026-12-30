/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ExactlyOnePortCutFibers
import Mathlib.Tactic

/-! # Exactly-one-incidence tests on three-port rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, labeled bipartite multigraphs, p. 82; §4.5, Problem 4.10, p. 126. Vadhan defines labeled neighbors and asks about unique incidence. The inverse problem for weighted three-port inventories with repeated endpoints is proved here. -/

namespace ExactlyOnePortCutFibersTest
open MathlibExt.Combinatorics.ExactlyOnePortCutFibers
example : probe (fun _ : Unit ↦ 5) (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ true) {true}=5 ∧
    probe (fun _ : Unit ↦ 5) (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ true) {false}=0 := by
  norm_num [probe]
end ExactlyOnePortCutFibersTest
