/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LandmarkDistanceReportSeparation
import Mathlib.Tactic

/-! # Robust binary landmark-distance measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Hamming distance and unique decoding, pp. 132–134. Vadhan defines Hamming distance and relates decoding ambiguity to intersecting balls. The candidate-difference audit for a distance-report code is proved here. -/

open MathlibExt.InformationTheory.LandmarkDistanceReportSeparation
namespace LandmarkDistanceReportSeparationTest
-- Complementary singleton supports in the binary two-cube have distance two.
example : readout ({true} : Finset Bool) {false}=2 := by decide
end LandmarkDistanceReportSeparationTest
