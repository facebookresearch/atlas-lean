/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourBaseFermatScreenThroughTenThousand

open MetaMathlibExt

example : ((List.range 10001).filter fun n ↦ decide (4≤n ∧ ¬n.Prime) &&
    [2,3,5,7].all (fun a ↦ decide (a^(n-1) ≡ 1 [MOD n]))) = [] :=
  four_base_fermat_screen_through_ten_thousand.2.2.2
