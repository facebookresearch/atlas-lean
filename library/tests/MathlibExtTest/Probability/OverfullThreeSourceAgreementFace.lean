/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OverfullThreeSourceAgreementFace
import Mathlib.Tactic

/-! # The agreement-loss face for three incompatible marginals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §6.1.1, Definition 6.2, p. 169. Vadhan compares finite output laws. The possible allocations of unavoidable mismatch in a joint sampler are studied here. -/

namespace OverfullThreeSourceAgreementFaceTest
open MathlibExt.Probability.OverfullThreeSourceAgreementFace

example : score (fun i j k : Bool ↦ if i=j ∧ j=k then 1/2 else 0) = 3 := by
  norm_num [score]

end OverfullThreeSourceAgreementFaceTest
