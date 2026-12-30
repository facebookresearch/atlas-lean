/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.ThresholdFamily

/-! # Tests for threshold classes indexed by computably enumerable sets -/

open Nat.Partrec Cslib.Decidability Cslib.MachineLearning.PACLearning

-- `h₃` labels the inputs below `3` by `1` and the others by `0`.
example : thresholdHypothesis 3 2 = true ∧ thresholdHypothesis 3 3 = false := by
  decide

-- `h₀` labels every input by `0`, and `h_ω` labels every input by `1`.
example (x : ℕ) : thresholdHypothesis 0 x = false ∧ constantOneHypothesis x = true := by
  simp [thresholdHypothesis, constantOneHypothesis]

-- The constant one hypothesis lies in every class of the family, even when `W_j` is empty.
example (j : ℕ) : constantOneHypothesis ∈ thresholdFamily j := by
  simp [thresholdFamily]

-- A threshold `h_i` lies in `𝒯_j` when the `j`-th code halts on `i`.
example (j i : ℕ) (h : Halts (Denumerable.ofNat Code j, i)) :
    thresholdHypothesis i ∈ thresholdFamily j :=
  Or.inl ⟨i, h, rfl⟩
