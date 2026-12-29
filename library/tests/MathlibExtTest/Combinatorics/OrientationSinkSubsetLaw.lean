/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OrientationSinkSubsetLaw
import Mathlib.Tactic

/-! # Joint sink events under independent edge orientations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32, is related background only: Vadhan averages the crossing count of a random vertex cut. This experiment randomizes edge orientations rather than vertex colors, and uses prescribed sink constraints. The orientation count and the binomial-moment identity are derived here. -/

open MathlibExt.Combinatorics.OrientationSinkSubsetLaw Finset
namespace OrientationSinkSubsetLawTest
-- Two parallel edges give one orientation with true as a sink. Opposite directions
-- on the two edges instead leave neither endpoint a sink.
example : sinks (fun _ : Bool ↦ false) (fun _ ↦ true) (fun _ ↦ true)={true} ∧
    sinks (fun _ : Bool ↦ false) (fun _ ↦ true) id=∅ := by decide +kernel
end OrientationSinkSubsetLawTest
