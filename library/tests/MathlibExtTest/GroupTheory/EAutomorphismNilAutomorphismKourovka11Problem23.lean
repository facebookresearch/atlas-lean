/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.EAutomorphismNilAutomorphismKourovka11Problem23
import MathlibExt.GroupTheory.BinaryBranchShift.DifferenceCycle
import MathlibExt.GroupTheory.BinaryBranchShift.FourCoordinates

/-! The shift separates the two properties. The identity satisfies both. -/

open MathlibExt.GroupTheory.EAutomorphismNilAutomorphismKourovka11Problem23Wanted
open MathlibExt.GroupTheory.BinaryBranchShift

example : ¬ eAutomorphismIsNil := eAutomorphismIsNil_refuted

example : IsEAutomorphism shift ∧ ¬ IsNilAutomorphism shift := by
  refine ⟨relative_fixed shift_four, fun h => ?_⟩
  obtain ⟨x, hx⟩ := persistent_difference
  obtain ⟨n, hn⟩ := h x
  exact hx n hn

example (G : Type) [Group G] :
    IsEAutomorphism (1 : MulAut G) ∧ IsNilAutomorphism (1 : MulAut G) := by
  constructor
  · intro A B _ _ hn
    by_contra! he
    exact hn fun x hx => by_contra fun h => he x hx h (by simp [delta])
  · exact fun x => ⟨1, by simp [delta]⟩
