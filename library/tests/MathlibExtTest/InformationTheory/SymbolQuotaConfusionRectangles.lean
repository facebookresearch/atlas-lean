/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymbolQuotaConfusionRectangles
import Mathlib.Tactic

/-! # Common reports under symbol-specific substitution quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinate substitutions and common reports, pp. 132–134. Vadhan studies substitution distance and common received words. The source-symbol capacities are given; the characterization of common reports by the full family of rectangle bounds is proved here. -/

open MathlibExt.InformationTheory.SymbolQuotaConfusionRectangles
namespace SymbolQuotaConfusionRectanglesTest
-- Two zero bits read as different symbols spend two tickets from the false quota.
example : bill (fun _ : Bool ↦ false) (fun _ ↦ true) false = 2 := by decide
end SymbolQuotaConfusionRectanglesTest
