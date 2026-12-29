/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.OddSplit

open MathlibExt.NumberTheory.BoundedTernary

-- At n = 51 the successive column pairs give (-7, 5), (6, -7) and (-7, 6).
example : ∃ x y z : ℕ, x ^ 2 + y ^ 2 = 51 + z ^ 2 ∧ x ^ 2 ≤ 51 ∧ y ^ 2 ≤ 51 ∧
    z ^ 2 ≤ 51 := by
  let p : RootDatum 51 := ⟨5, 4, -7, by decide, by decide, ⟨-3, 2, by decide⟩⟩
  apply OddSplit.represent
  apply p.oddSplit_of_small (Cylinder.start 0)
  all_goals unfold RootDatum.Small; decide
