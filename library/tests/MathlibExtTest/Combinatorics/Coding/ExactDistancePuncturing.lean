/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ExactDistancePuncturing
import Mathlib.Tactic

namespace ExactPunctureTest

open MathlibExt.Combinatorics.Coding.ExactPuncture Finset
private def C : Finset (Fin 4 → Bool) := {![false,false,false,false], ![true,true,false,false]}
private def active : Finset (Fin 4) := {0}
private def inactive : Finset (Fin 4) := {2}
private def both : Finset (Fin 4) := {0,1}

-- Deleting one coordinate always preserves these two words, but the distance decreases
-- only for an active coordinate. Deleting the entire disagreement set collapses the code.
example : HasMinimum C 2 ∧ HasMinimum (C.image activeᶜ.restrict) 1 ∧
    HasMinimum (C.image inactiveᶜ.restrict) 2 ∧ (C.image bothᶜ.restrict).card = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first | (unfold HasMinimum; constructor <;> decide +kernel) | decide +kernel

-- Conversely the equality criterion does not just give a sufficient choice of coordinates.
example : ¬HasMinimum (C.image inactiveᶜ.restrict) 1 := by
  have hC : HasMinimum C 2 := by unfold HasMinimum; decide +kernel
  have h := minimum_iff C hC inactive (by decide)
  intro hbad
  have hh := h.mp (by simpa only [show 2 - inactive.card = 1 by decide] using hbad)
  exact (by decide +kernel : ¬∃ x ∈ C, ∃ y ∈ C,
    hammingDist x y = 2 ∧ ∀ i ∈ inactive, x i ≠ y i) hh

end ExactPunctureTest
