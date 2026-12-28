/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CentralTiltOracleMinimax
import Mathlib.Tactic

/-! # Robust oracle effort over a continuous tilt family

Vadhan estimates a bounded oracle average. Here its stratum weights vary with a scalar tilt,
whereas the sampling proposal must be fixed.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.3.1, Computational Problem 2.23, p.
24)][vadhan2012pseudorandomness]. -/

namespace CentralTiltOracleMinimaxTest
open MathlibExt.Probability.CentralTiltOracleMinimax

example : bill 1 1 (7/15) (1/15) (7/15) = 15/7 ∧
    bill 1 2 (7/15) (1/15) (7/15) < 15/7 := by norm_num [bill]

end CentralTiltOracleMinimaxTest
