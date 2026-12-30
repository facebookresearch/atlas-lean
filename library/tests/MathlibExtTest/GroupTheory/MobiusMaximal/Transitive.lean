/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusMaximal.Transitive

open Filter MobiusMaximal

/-- A continuous function satisfying the two-point relation at all scales has the stated
growth alternative, including the constant case. -/
example (v : ℝ → ℝ) (hv : Continuous v) (h : ∀ x y, x < y → v x = v y) :
    (∃ c, ∀ x, v x = c) ∨ Tendsto v atTop atTop ∨ Tendsto v atTop atBot := by
  refine growth_of_affine_relation (s := {0, 1}) (q := id) (j := (0 : ℝ))
    (w := fun i => 1 - 2 * i) hv Function.injective_id (by simp) (by norm_num) ?_
  intro x a ha
  have he := h x (a + x) (by linarith)
  simp [he]
  ring
