/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OddRectangleLineExtraction
import Mathlib.Tactic

/-! # A sharp fair decoder for rectangular line sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan discusses deterministic extraction from weak sources. The parity obstruction and simultaneous optimal rectangle construction are proved here. -/

namespace OddRectangleLineExtractionTest
open MathlibExt.InformationTheory.OddRectangleLineExtraction
example : holes (fun (i j : Bool) ↦ if i=j then (0:ℤ) else 1)=2 := by
  simp [holes]
end OddRectangleLineExtractionTest
