/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.BlackScholesMaturityLimit

/-! # Tests for `Domains.Economics.Finance.BlackScholesMaturityLimit` -/

namespace DomainsTest.Economics.Finance.BlackScholesMaturityLimit

open Filter MathlibExt.Probability.Finance.BlackScholes Topology
open MathlibExt.Probability.Finance.BlackScholesMaturityLimit

-- In the money: spot 120, strike 100.
example : Tendsto (fun t => blackScholesCall 120 100 (1 / 20) (1 / 5) (1 - t)) (𝓝[<] 1)
    (𝓝 20) := by
  convert tendsto_blackScholesCall_maturity (s := 120) (K := 100) (r := 1 / 20) (σ := 1 / 5)
    (T := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2
  norm_num

-- At the money the limit is `0`.
example {K r σ T : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) (hr : 0 < r) :
    Tendsto (fun t => blackScholesCall K K r σ (T - t)) (𝓝[<] T) (𝓝 0) := by
  simpa using tendsto_blackScholesCall_maturity hK hσ hT hr hK

-- Out of the money the limit is `0`.
example : Tendsto (fun t => blackScholesCall 80 100 (1 / 20) (1 / 5) (1 - t)) (𝓝[<] 1)
    (𝓝 0) := by
  convert tendsto_blackScholesCall_maturity (s := 80) (K := 100) (r := 1 / 20) (σ := 1 / 5)
    (T := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2
  norm_num

end DomainsTest.Economics.Finance.BlackScholesMaturityLimit
