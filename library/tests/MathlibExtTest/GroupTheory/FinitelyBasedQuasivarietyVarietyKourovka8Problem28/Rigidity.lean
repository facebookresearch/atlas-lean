/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Rigidity

open MathlibExt.GroupTheory.QuasivarietyTests

example : ∃ n : ℕ, ∀ q : ℕ, q.Prime → n < q → ∀ u : ℤ, (q : ℤ) ∣ u ↔ (q : ℤ) ∣ -u := by
  apply transfer (AddMonoidHom.id ℤ) (-(AddMonoidHom.id ℤ)) 1 1 isCoprime_one_left
  · intro y k; exact dvd_neg.symm
  · decide
