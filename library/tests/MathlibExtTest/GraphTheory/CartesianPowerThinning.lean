/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.CartesianPowerThinning

/-! # Thinning a power of the complete graph on four vertices -/

open SimpleGraph

/-- The input can have triangles even when the requested girth excludes them. -/
example : ∃ d, ∃ H ≤ (⊤ : SimpleGraph (Fin 4)).cartesianPower d,
    5 ≤ H.egirth ∧ ¬ H.Colorable 3 := by
  apply exists_high_girth_cartesianPower _ _ 5
  rintro ⟨c⟩
  have hi : Function.Injective c := by
    intro x y he
    by_contra hn
    exact c.valid (show (⊤ : SimpleGraph (Fin 4)).Adj x y from hn) he
  have h := Fintype.card_le_of_injective c hi
  simp at h
