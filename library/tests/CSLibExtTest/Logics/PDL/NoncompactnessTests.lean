/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.PDL.Noncompactness

/-!
# The zero-step case of PDL noncompactness
-/

open Cslib.PDL

namespace CSLibExtTest.Logics.PDL.Noncompactness

/-- Forbidding length zero alone still allows the atom to be reached later. -/
example : ∃ (W : Type) (M : Model W Unit Unit) (w : W),
    Sat M (.dia (.star (.atomic ())) (.atom ())) w ∧ ¬ Sat M (.atom ()) w := by
  let φ : Formula Unit Unit := .dia (.star (.atomic ())) (.atom ())
  let ψ : Formula Unit Unit := .imp (.atom ()) .bot
  obtain ⟨W, M, w, hw⟩ := (noncompactness.{0} () ()).1 {φ, ψ} (by
    refine Set.insert_subset (Set.mem_insert _ _) (Set.singleton_subset_iff.mpr ?_)
    exact Set.mem_insert_of_mem _ ⟨0, rfl⟩) ((Set.finite_singleton ψ).insert φ)
  exact ⟨W, M, w, hw φ (by simp), hw ψ (by simp)⟩

/-- If every positive length is forbidden, the star witness must be the current world. -/
example {W : Type} (M : Model W Unit Unit) (w : W)
    (h : Sat M (.dia (.star (.atomic ())) (.atom ())) w)
    (hpos : ∀ n : ℕ, ¬ Sat M ((Formula.dia (.atomic ()))^[n + 1] (.atom ())) w) :
    Sat M (.atom ()) w := by
  by_contra hzero
  apply (noncompactness.{0} () ()).2
  refine ⟨W, M, w, ?_⟩
  rintro _ (rfl | ⟨_ | n, rfl⟩)
  · exact h
  · exact hzero
  · exact hpos n

end CSLibExtTest.Logics.PDL.Noncompactness
