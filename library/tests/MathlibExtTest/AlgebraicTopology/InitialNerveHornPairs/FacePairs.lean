/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.FacePairs

open SSet SSet.stdSimplex
open scoped Simplicial

-- Two pairs, on the supports containing 0 and 2, with 3 optional.
example : innerAnodyneExtensions
    (Subcomplex.homOfLE (le_top :
      (face.{0} ({0}ᶜ : Finset (Fin 4)) ⊔ face {2}ᶜ) ≤ ⊤)) := by
  apply innerAnodyneExtensions_of_face_pairs _ 1
  intro S _ h
  rw [face_le_sup_iff, face_le_face_iff, face_le_face_iff, not_or] at h
  have h₀ : 0 ∈ S := by
    by_contra hn
    exact h.1 fun i hi => Finset.mem_compl.mpr fun he =>
      hn ((Finset.mem_singleton.mp he) ▸ hi)
  have h₂ : 2 ∈ S := by
    by_contra hn
    exact h.2 fun i hi => Finset.mem_compl.mpr fun he =>
      hn ((Finset.mem_singleton.mp he) ▸ hi)
  refine ⟨⟨0, h₀, by decide⟩, ⟨2, h₂, by decide⟩, le_top, ?_⟩
  rw [face_le_sup_iff, face_le_face_iff, face_le_face_iff, not_or]
  exact ⟨fun he => by simpa using he (Finset.mem_erase.mpr ⟨by decide, h₀⟩),
    fun he => by simpa using he (Finset.mem_erase.mpr ⟨by decide, h₂⟩)⟩
