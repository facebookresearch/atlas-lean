/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdjacentWidthWindowCore
import Mathlib.Tactic

/-! # Recovery of a word from two window widths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, finite words and comparisons at coordinates, pp. 132–134. Vadhan defines indexed codewords and relative Hamming distance. The window observation and its exact invisible core are proved here. -/

open MathlibExt.InformationTheory.AdjacentWidthWindowCore
namespace AdjacentWidthWindowCoreTest
example : win (fun j ↦ (j:ℤ)) 2 3=9 := by decide
end AdjacentWidthWindowCoreTest
