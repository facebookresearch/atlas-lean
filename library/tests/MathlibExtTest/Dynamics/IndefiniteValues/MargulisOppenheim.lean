/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.MargulisOppenheim
import Mathlib.Tactic.NormNum

/-! # Negative intervals for indefinite irrational forms -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (Q : QuadraticForm ℝ (Fin 3 → ℝ))
    (hindef : (∃ v, 0 < Q v) ∧ ∃ v, Q v < 0)
    (hnondeg : ∀ x, (∀ v, Q (v + x) = Q (v - x)) → x = 0)
    (hirr : ¬ ∃ (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℤ),
      ∀ x, Q x = c * ∑ i, ∑ j, (A i j : ℝ) * x i * x j) :
    ∃ z : Fin 3 → ℤ, Q (fun i => (z i : ℝ)) ∈ Set.Ioo (-2) (-1) := by
  have hd := UnipotentFlowsWanted.margulis_oppenheim le_rfl Q hindef hnondeg hirr
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hd.exists_between (by norm_num : (-2 : ℝ) < -1)
  exact ⟨z, hz⟩

end MathlibExt.Dynamics.IndefiniteValues
