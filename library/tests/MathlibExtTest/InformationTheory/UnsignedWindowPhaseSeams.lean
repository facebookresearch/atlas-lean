/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnsignedWindowPhaseSeams
import Mathlib.Tactic

/-! # Seams of sign ambiguity in unsigned window scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan describes relative Hamming agreement for symbols. The
two-width unsigned-scan compatibility theorem is local. -/

namespace UnsignedWindowPhaseSeamsTest
open MathlibExt.InformationTheory.UnsignedWindowPhaseSeams

example : scan (fun i ↦ if i%4=0 ∨ i%4=3 then 1 else -1) 0 4=0 ∧
    scan (fun i ↦ if i%2=0 then 1 else -1) 1 5= -1 := by decide

end UnsignedWindowPhaseSeamsTest
