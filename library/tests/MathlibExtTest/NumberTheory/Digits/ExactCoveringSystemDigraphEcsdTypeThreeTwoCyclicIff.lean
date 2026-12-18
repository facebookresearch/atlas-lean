/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeTwoCyclicIff

/-! # Tests for cyclic vertices of `G(-2n + 1, -2n + a)` for `a ≡ 1 mod 3` -/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeTwoCyclicIff

open MetaMathlibExt Relation

-- The directed cycle 0 → 1 → 2 → 0 in `G(-2n + 1, -2n + 4)`.
private theorem walk_zero :
    TransGen (ecsdAdj ![-2, -2] ![1, ((4 : ℕ) : ℤ)]) 0 0 := by
  have h01 : ecsdAdj ![-2, -2] ![1, ((4 : ℕ) : ℤ)] 0 1 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))
  have h12 : ecsdAdj ![-2, -2] ![1, ((4 : ℕ) : ℤ)] 1 2 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  have h20 : ecsdAdj ![-2, -2] ![1, ((4 : ℕ) : ℤ)] 2 0 :=
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))
  exact (TransGen.single h01 |>.tail h12).tail h20

-- The closed walk at 0 forces the interval bounds.
example : -(((4 : ℕ) : ℤ) - 1) < 3 * (0 : ℤ) ∧ 3 * (0 : ℤ) < 2 * ((4 : ℕ) : ℤ) :=
  (ecsd_type_three_two_cyclic_iff 4 ⟨2, rfl⟩ (by decide) 0).mp walk_zero

-- The interior vertex 1 of the interval for `a = 4` is cyclic.
example : TransGen (ecsdAdj ![-2, -2] ![1, ((4 : ℕ) : ℤ)]) 1 1 :=
  (ecsd_type_three_two_cyclic_iff 4 ⟨2, rfl⟩ (by decide) 1).mpr ⟨by norm_num, by norm_num⟩

-- The extreme vertex 2 of the interval for `a = 4` is cyclic.
example : TransGen (ecsdAdj ![-2, -2] ![1, ((4 : ℕ) : ℤ)]) 2 2 :=
  (ecsd_type_three_two_cyclic_iff 4 ⟨2, rfl⟩ (by decide) 2).mpr ⟨by norm_num, by norm_num⟩

-- The vertex 3 lies outside the interval for `a = 4`, hence is not cyclic.
example : ¬ TransGen (ecsdAdj ![-2, -2] ![1, ((4 : ℕ) : ℤ)]) 3 3 := by
  intro h
  have hb := (ecsd_type_three_two_cyclic_iff 4 ⟨2, rfl⟩ (by decide) 3).mp h
  norm_num at hb

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeTwoCyclicIff
