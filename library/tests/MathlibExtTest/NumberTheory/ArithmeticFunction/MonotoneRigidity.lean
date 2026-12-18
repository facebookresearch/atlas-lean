/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MonotoneRigidity

open ArithmeticFunction Real

-- Even on a noncoprime product additivity follows, not as a hypothesis.
example {f : ℕ → ℝ} (hm : MonotoneOn f (Set.Ici 1))
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a + f b) :
    f 4 = 2 * f 2 := by
  obtain ⟨c, _, hc⟩ := monotone_coprime_additive_eq_log hm ha
  rw [hc 4 (by decide), hc 2 (by decide)]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; ring

#print axioms ArithmeticFunction.monotone_coprime_additive_eq_log
