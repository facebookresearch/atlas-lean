/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.ThirdColumn
import Mathlib.Tactic.Ring

/-! # The third pivot survives eliminating the first two directions -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (Q : QuadraticForm ℝ (Fin 3 → ℝ))
    (h : ∀ x, (∀ v, Q (v + x) = Q (v - x)) → x = 0)
    {a b : Fin 3 → ℝ} (ha : 0 < Q a) (hb : Q b < 0) :
    ∃ (c : Fin 3 → ℤ) (x y : ℝ),
      Q (x • a + y • b + (fun i => (c i : ℝ))) ≠ 0 := by
  obtain ⟨c, B, C, p, q, r, -, hC, he⟩ := third_column Q le_rfl h ha hb
  refine ⟨c, p * r - q, -r, ?_⟩
  have hh := he (p * r - q) (-r) 1
  rw [one_smul] at hh
  rw [hh, show p * r - q + p * -r + q * 1 = 0 by ring]
  simpa using hC

end MathlibExt.Dynamics.IndefiniteValues
