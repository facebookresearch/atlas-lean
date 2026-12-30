/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MultiscoreProposalRiskCertificate
import Mathlib.Tactic

/-! # Common proposals for several oracle totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Vadhan estimates one oracle average and samples tagged occurrences for DNF counting. The common-proposal worst-second-moment certificate for multiple score functions is derived here. -/

open MathlibExt.Probability.MultiscoreProposalRiskCertificate Finset
namespace MultiscoreProposalRiskCertificateTest
-- Two scores supported on different points have equal second moments under a fair
-- proposal. Moving the proposal probability toward one score raises the other to four.
private def f (j i : Bool) : ℝ := if i=j then 1 else 0
example : second (f true) (fun _ ↦ 1/2)=2 ∧ second (f false) (fun i ↦ if i then 3/4 else 1/4)=4 := by
  norm_num [second,f,Fintype.sum_bool]
end MultiscoreProposalRiskCertificateTest
