/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosMinimumOverlapHaugland
import Mathlib.Tactic.NormNum


/-!
# Haugland's unpublished 1993 upper bound for minimum overlap

We prove the upper bound $C_{1b} \le 0.385694$ by weakening the proved 1996 bound
$C_{1b} \le 0.382002$.

Source: Jan Kristian Haugland, unpublished (1993), as recorded in
*Optimization Constants in Mathematics* (crowdsourced repository curated by Terence Tao),
Constant 1b, https://teorth.github.io/optimizationproblems/constants/1b.html.

Source: Optimization Problems, Constant 1b, frozen at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, `constants/1b.md`, SHA-256
`1c51678108c90a2e841e1b49fa97940e4e1870324e1d949ddcb5b4345a0153ec`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

/-- **Haugland's unpublished 1993 upper bound for the minimum-overlap constant.** The continuous
Erdős minimum-overlap constant $C_{1b}$ satisfies $C_{1b} \le 0.385694$.

Source: Haugland, unpublished 1993, recorded by Optimization Problems 1b. -/
public theorem upperBound_Haugland_unpublished_1993_holds :
  upperBound_Haugland_unpublished_1993
    := by
  exact le_trans upperBound_H1996_holds (by norm_num)


end MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted
