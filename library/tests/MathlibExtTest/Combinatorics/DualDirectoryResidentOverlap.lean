/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DualDirectoryResidentOverlap
import Mathlib.Tactic

/-! # Resident-key overlap between two bucket assignments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary storage and overwrite collisions, pp. 66–67. Vadhan describes bucket-indexed dictionary storage. Independent choices of residents in two fixed directories and the full interval of overlap counts are studied here. -/

open MathlibExt.Combinatorics.DualDirectoryResidentOverlap
namespace DualDirectoryResidentOverlapTest
-- These two single-bucket directories choose different residents.
example : overlap (fun _ : Unit ↦ true) (fun _ : Unit ↦ false)=0 := by decide
end DualDirectoryResidentOverlapTest
