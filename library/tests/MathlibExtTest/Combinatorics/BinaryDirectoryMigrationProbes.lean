/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BinaryDirectoryMigrationProbes
import Mathlib.Tactic

/-! # Recovering a binary migration from local collision changes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing and collisions, pp. 66–67. Vadhan uses collisions in a fixed directory. The two-bucket migration probes and their inverse up to reversing both bucket signs are proved here. -/

namespace BinaryDirectoryMigrationProbesTest
open MathlibExt.Combinatorics.BinaryDirectoryMigrationProbes
example : change 3 (fun i : Bool ↦ if i then 2 else -2) {true}=16 ∧
    change 3 (fun i : Bool ↦ if i then 2 else -2) {false,true}=0 := by
  norm_num [change,Finset.sum_insert,Finset.sum_singleton]
end BinaryDirectoryMigrationProbesTest
