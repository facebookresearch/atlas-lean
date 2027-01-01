/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.PseudoBayesianDrift

/-!
# Endpoint and interior drift-balance ratios
-/

@[expose] public section

open Real Set

namespace Cslib.Algorithms.Networking.SlottedMultiaccess.Tests

-- Equal rates exp(-1)/2 give a zero at 1, unique even among candidates above 1.
example (a : ℝ) (ha : 0 ≤ a) : pseudoBayesianDrift 0 a = 0 ↔ a = 1 := by
  have h := half_lt_self (exp_pos (-1))
  obtain ⟨β, _, _, hu, _⟩ :=
    (exists_driftBalanceRatio (half_pos (exp_pos (-1))) h le_rfl h.le).2
  rw [sub_self] at hu
  constructor
  · intro hz
    exact (hu a ha hz).trans (hu 1 zero_le_one (pseudoBayesianDrift_one 0)).symm
  · rintro rfl
    exact pseudoBayesianDrift_one 0

-- At the largest permitted estimate the same arrival rate gives an interior zero.
example : ∃ β ∈ Ioo (0 : ℝ) 1,
    pseudoBayesianDrift (exp (-1) - exp (-1) / 2) β = 0 ∧ exp (-1) / 2 < β * exp (-β) := by
  have h := half_lt_self (exp_pos (-1))
  obtain ⟨β, hβ, hz, _, hs⟩ :=
    (exists_driftBalanceRatio (half_pos (exp_pos (-1))) h h.le le_rfl).2
  refine ⟨β, ⟨hβ.1, lt_of_le_of_ne hβ.2 ?_⟩, hz, hs⟩
  rintro rfl
  rw [pseudoBayesianDrift_one] at hz
  exact (sub_pos.mpr h).ne' hz

end Cslib.Algorithms.Networking.SlottedMultiaccess.Tests
