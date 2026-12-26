/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem92.Primes

open MathlibExt.Geometry.Equidistance

-- At the lower endpoint even the full product is nonsquare.
example : ∃ S : Finset ℕ, S.card = 5 ∧ ¬ IsSquare (∏ p ∈ S, p * (p % 8)) := by
  obtain ⟨S, hs, _, hi, _⟩ := small_radicands 5 le_rfl
  exact ⟨S, hs, hi S (Finset.Subset.refl _) (Finset.card_pos.mp (by omega))⟩

#print axioms MathlibExt.Geometry.Equidistance.small_radicands
#print axioms MathlibExt.Geometry.Equidistance.small_primes
