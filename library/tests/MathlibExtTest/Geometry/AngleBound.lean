/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AngleBound

open WantedExt.Geometry.AngleBoundWanted

variable {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {p q : EuclideanSpace ℝ (Fin d)}

-- Repeating a point must not contribute an angle, even when the two points differ.
example (hA : A ⊆ {p, q}) : (angleBound A).val = 0 := by
  refine le_antisymm ((angleBound A).property.2.2.2 0 le_rfl Real.pi_pos.le ?_)
    (angleBound A).property.1
  intro x hx y hy z hz hxy hyz hxz
  have hx' := hA hx
  have hy' := hA hy
  have hz' := hA hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy' hz'
  grind

-- A straight angle forces the other endpoint of the interval, even in an infinite set.
example (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) (hm : midpoint ℝ p q ∈ A) :
    (angleBound A).val = Real.pi := by
  refine le_antisymm (angleBound A).property.2.1 ?_
  refine (EuclideanGeometry.angle_midpoint_eq_pi p q hpq).symm.le.trans ?_
  exact (angleBound A).property.2.2.1 p hp _ hm q hq (by simpa) (by simpa) hpq
