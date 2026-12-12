/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrefixSpliceDistanceAutocorrelation
import Mathlib.Tactic

/-! # Distances between one-breakpoint word splices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, relative Hamming distance, pp. 132–134. Vadhan measures the fraction of differing coordinates. Here raw distances of prefix-suffix splices and their autocorrelation ambiguity are proved. -/

open MathlibExt.InformationTheory.PrefixSpliceDistanceAutocorrelation
namespace PrefixSpliceDistanceAutocorrelationTest
example : (Set.Iio (2 : ℕ)).piecewise (fun _ ↦ true) (fun _ ↦ false) 2=false := by decide
end PrefixSpliceDistanceAutocorrelationTest
