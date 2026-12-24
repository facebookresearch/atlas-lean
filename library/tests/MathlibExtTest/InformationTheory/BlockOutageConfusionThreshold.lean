/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlockOutageConfusionThreshold
import Mathlib.Tactic

/-! # Block outages and residual symbol errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.3, p. 133, and Proposition 5.5 with its proof, p. 134; §5.5, Problem 5.2, pp. 159–160. Vadhan defines Hamming decoding and asks about concatenating two codes; the counting argument in the proof of Proposition 5.5 gives the confusion criterion on the surviving positions. The worst-mask characterization is proved here. -/

open MathlibExt.InformationTheory.BlockOutageConfusionThreshold
namespace BlockOutageConfusionThresholdTest
-- All mismatches are in the second block. Erasing it removes both, unlike erasing the first.
private def x (_ : Bool × Bool) := false
private def y (v : Bool × Bool) := v.1
example : (mismatch x y {true}).card=0 ∧ (mismatch x y {false}).card=2 := by decide +kernel
end BlockOutageConfusionThresholdTest
