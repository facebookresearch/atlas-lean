/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorCountMoments

example : (∑ n ∈ Finset.range 12, (({2, 3} : Finset ℕ).filter (· ∣ n + 1)).card ^ 2) = 14 :=
  (Nat.divisor_count_moments {2, 3} 12).2.trans (by decide)
