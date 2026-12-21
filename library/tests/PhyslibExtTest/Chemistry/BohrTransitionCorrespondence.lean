/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.BohrTransitionCorrespondence

/-!
# Bohr transition-frequency correspondence checks

Consumers of `WantedExt.Physics.bohr_transition_correspondence`: the jump from the second to the
first level in closed form, and the lower finite-index bound at every level `n ≥ 2`.
-/

public section

namespace PhyslibExtTest.Chemistry.BohrTransitionCorrespondence

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

-- The jump from the second level to the first.
example {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    (hydrogenEnergy 1 R 2 - hydrogenEnergy 1 R ⟨2 - 1, by decide⟩) / h =
      R / h * ((1 : ℝ) * (2 * 2 - 1)) / (2 ^ 2 * (2 - 1) ^ 2) := by
  have key := (WantedExt.Physics.bohr_transition_correspondence hR hh).1 2 1 le_rfl (by decide)
  simpa using key

-- At every level `n ≥ 2`, the emitted frequency exceeds the orbital frequency.
example {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    2 * R / (h * ((n : ℕ) : ℝ) ^ 3) <
      (hydrogenEnergy 1 R n - hydrogenEnergy 1 R
        ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn)⟩) / h := by
  have key := ((WantedExt.Physics.bohr_transition_correspondence hR hh).2.2.1 n hn).1
  simpa [Nat.lt_of_lt_of_le Nat.one_lt_two hn] using key

end PhyslibExtTest.Chemistry.BohrTransitionCorrespondence
