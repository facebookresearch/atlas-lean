/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EntropyMatchedAgreementRankings
import Mathlib.Tactic

/-! # Entropy-matched sources with prescribed independent agreement rankings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, p. 181. Vadhan relates collision probability and entropy of order two. The equal-Shannon-entropy family realizing arbitrary finite agreement scores is constructed here. -/

namespace EntropyMatchedAgreementRankingsTest
open Finset

-- Signed differences of multiplicities at weights 1,2,4,8,16,32. A shared positive
-- baseline turns them into two full-support laws; their heaviest counts coincide.
private def d : Fin 6 → ℤ := ![24,-52,38,-11,1,0]

example : (∑ i, d i) = 0 ∧ (∑ i, d i * 2 ^ i.val) = 0 ∧
    (∑ i, d i * (i.val : ℤ) * 2 ^ i.val) = 0 ∧
    (∑ i, d i * 4 ^ i.val) < 0 ∧ 0 < ∑ i, d i * 8 ^ i.val := by decide

end EntropyMatchedAgreementRankingsTest
