/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums

import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

/-- **The value of $\gamma$ for $p = 5$, $d = 4$, $r = 4$.** In this case
$\gamma = ((p - 1) r + (p + 1))/d = 11/2$. -/
public theorem towerGamma_five_four_four : towerGamma 5 4 4 = 11 / 2 := by
  norm_num [towerGamma]

end MetaMathlibExt
