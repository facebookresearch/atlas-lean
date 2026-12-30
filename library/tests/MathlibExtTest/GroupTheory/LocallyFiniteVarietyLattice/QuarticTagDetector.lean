/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.QuarticTagDetector

/-! The identity selects exactly the matching index and the zero map gives zero. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open Classical in
example (i j : Fin 2) :
    (∑ t ∈ selected i, if pull t id = tag j then (1 : K) else 0) =
      if i = j then 1 else 0 := by
  simpa [Function.bijective_id, Fin.val_inj] using
    selected_coefficient i j (LinearMap.id : Space 2 →ₗ[K] Space 2)

open Classical in
example (i j : Fin 2) :
    (∑ t ∈ selected i,
        if pull t (0 : Space 2 →ₗ[K] Space 2) = tag j then (1 : K) else 0) = 0 := by
  have h : ¬Function.Bijective (⇑(0 : Space 2 →ₗ[K] Space 2)) := by
    intro e
    exact one_ne_zero (e.1 (a₁ := 1) (a₂ := 0) rfl)
  simpa only [ite_eq_right h] using
    selected_coefficient i j (0 : Space 2 →ₗ[K] Space 2)
