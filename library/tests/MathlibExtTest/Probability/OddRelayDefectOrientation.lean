/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddRelayDefectOrientation
import Mathlib.Tactic

/-! # Oriented idle-site law of a congested relay ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite probability laws through event probabilities. The optimal oriented relay schedule and its forced idle-site frequencies are local. -/

namespace OddRelayDefectOrientationTest
open MathlibExt.Probability.OddRelayDefectOrientation

example : List.ofFn (schedule (m := 2) 1 true) = [false,true,true,false,true] ∧
    List.ofFn (schedule (m := 2) 1 false) = [false,false,true,false,true] := by decide

end OddRelayDefectOrientationTest
