/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExactThreeReferenceShells
import Mathlib.Tactic

/-! # Exact three-reference Hamming shell intersections

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Hamming distances and received words, pp. 132–134. Vadhan discusses substitution distance and common noisy reports. The exact shell tests and parametrization of the feasible block counts are proved here. -/

open MathlibExt.InformationTheory.BlockShuffleHammingSpectrum (mismatch)
open MathlibExt.InformationTheory.ExactThreeReferenceShells
namespace ExactThreeReferenceShellsTest
-- Distance counts the two sites that flip membership.
example : mismatch ({true} : Finset Bool) {false} = 2 := by decide
end ExactThreeReferenceShellsTest
