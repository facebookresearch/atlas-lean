/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MidpointWalkFairExtraction
import Mathlib.Tactic

/-! # Fair bits and midpoint branch collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite graph walks, pp. 35–36; §6.1.1, extraction, pp. 167–170. Vadhan uses graph-walk transitions and defines extraction from random sources. The fair orientation bit with abstention on ties is von Neumann's extractor (Vadhan §6.1.1, p. 167, credited to von Neumann in §6.5). The midpoint experiment and its exact abstention law are proved here. -/

open MathlibExt.Probability.MidpointWalkFairExtraction
namespace MidpointWalkFairExtractionTest
-- Two fair independent steps along a specified binary limb have weight one quarter.
example : limb (fun _ _ : Bool ↦ 1/2) 2 true (fun _ ↦ false)=1/4 := by norm_num [limb]
end MidpointWalkFairExtractionTest
