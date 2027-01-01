/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeClassesNoReal.Chain

/-!
# Tests for coverage by inverse classes
-/

open MathlibExt.GroupTheory.ThreeClassesNoReal

/-- Coverage is closed under inversion, even before passing to the limit. -/
example {G : Type} [Group G] {a x : G} (h : Covered a x) : Covered a x⁻¹ := by
  rcases h with rfl | h | h
  · exact .inl inv_one
  · exact .inr (.inr (inverse_conj h))
  · exact .inr (.inl (by simpa only [inv_inv] using inverse_conj h))

/-- In the integers, the class of the square is still missing at the initial generator. -/
example : ¬ Covered (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (2 : ℤ)) := by
  simp only [Covered, isConj_iff_eq]
  decide
