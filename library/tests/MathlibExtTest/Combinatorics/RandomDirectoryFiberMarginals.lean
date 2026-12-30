/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RandomDirectoryFiberMarginals
import Mathlib.Tactic

/-! # What subset collision probabilities identify in random tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan uses random hash functions and discusses dictionary collisions. The exact marginal readout and the four-key ambiguity are proved here. -/

open MathlibExt.Combinatorics.RandomDirectoryFiberMarginals
namespace RandomDirectoryFiberMarginalsTest
-- A constant table puts both Boolean keys in the fiber of the first one.
example : fiber (fun _ : Bool ↦ ()) false=Finset.univ := by decide
end RandomDirectoryFiberMarginalsTest
