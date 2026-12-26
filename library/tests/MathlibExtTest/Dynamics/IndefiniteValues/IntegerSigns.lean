/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.IntegerSigns

/-! # Separating integer values -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (Q : QuadraticForm ℝ (Fin 3 → ℝ)) (h : (∃ v, 0 < Q v) ∧ ∃ v, Q v < 0)
    (hi : ¬ ∃ (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℤ),
      ∀ x, Q x = c * ∑ i, ∑ j, (A i j : ℝ) * x i * x j) :
    ∃ a b : Z3, 0 < Q (realCol a) ∧ Q (realCol b) < 0 ∧ Q (realCol a) ≠ -Q (realCol b) := by
  obtain ⟨a, b, L, ha, hb, he, hne⟩ := integer_signs Q h hi
  refine ⟨a, b, ha, hb, fun hh => hne ?_⟩
  change L (Q (realCol a)) = 0 at he
  rw [hh, map_neg, neg_eq_zero] at he
  exact he

end MathlibExt.Dynamics.IndefiniteValues
