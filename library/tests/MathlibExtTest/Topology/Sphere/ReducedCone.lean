/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.ReducedCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section

open Metric Set AlgebraicTopology.ReducedCone
open scoped unitInterval

namespace ReducedConeTest

private abbrev topEnd : sphere (3 : ℝ) 2 := ⟨5, by norm_num [mem_sphere, Real.dist_eq]⟩
private abbrev otherEnd : sphere (3 : ℝ) 2 := ⟨1, by norm_num [mem_sphere, Real.dist_eq]⟩
private abbrev quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩
private abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev mid : closedBall (3 : ℝ) 2 := ⟨3, by simp⟩

-- The reduced cone on the two endpoints of [1,5] is that interval. The wedge goes to 5,
-- not to its center 3. The other branch runs from 5 to 1 as height increases.
example : (diskHomeomorph topEnd (Pointed.smash.mk (X := Pointed.of (0 : I))
    (Y := Pointed.of topEnd) quarter otherEnd)).val = 4 := by
  rw [diskHomeomorph_mk]
  norm_num [chordMap, AffineMap.lineMap_apply_module, quarter, topEnd, otherEnd]

example (t : I) : chordMap topEnd (t, topEnd) = chordMap topEnd (0, otherEnd) :=
  (chordMap_eq_iff topEnd _ _).mpr (.inr ⟨.inr rfl, .inl rfl⟩)

-- Recover the uncollapsed pair from a disk point using the public inverse formula: the far
-- endpoint is 1, at height one half. Both the interval orientation and the marked pole matter.
example : (diskHomeomorph topEnd).symm mid = Pointed.smash.mk (X := Pointed.of (0 : I))
    (Y := Pointed.of topEnd) half otherEnd := by
  obtain ⟨t, x, he, hx, ht⟩ := diskHomeomorph_inverse_coords topEnd mid (by norm_num)
  have hx' : x = otherEnd := by
    apply Subtype.ext
    norm_num [EuclideanGeometry.Sphere.secondInter, Real.inner_apply, topEnd, mid, otherEnd] at hx ⊢
    exact hx
  subst x
  have ht' : t = half := by
    apply Subtype.ext
    norm_num [half, Real.dist_eq, topEnd, mid, otherEnd] at ht ⊢
    exact ht
  subst t
  exact he

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev side (j : Fin 2) : sphere (0 : E) 1 := ⟨EuclideanSpace.single j 1, by simp⟩

-- The midpoint of a chord of the unit circle from (1,0) to (0,1) is (1/2,1/2), not a
-- radial segment from the origin. It is an interior point, while the whole top circle is fixed.
example : (chordMap (side 0) (half, side 1)).val 0 = 1 / 2 ∧
    (chordMap (side 0) (half, side 1)).val 1 = 1 / 2 := by
  norm_num [chordMap, AffineMap.lineMap_apply_module, half, side]

example : (chordMap (side 0) (half, side 1)).val ∉ sphere (0 : E) 1 := by
  rw [chordMap_mem_sphere_iff]
  have h : side 1 ≠ side 0 := by
    intro he
    have hn := congrArg (fun z : sphere (0 : E) 1 ↦ z.val 0) he
    norm_num [side] at hn
  simp [half, h, Subtype.ext_iff]

example (x : sphere (0 : E) 1) :
    (diskHomeomorph (side 0) (Pointed.smash.mk (X := Pointed.of (0 : I))
      (Y := Pointed.of (side 0)) 1 x)).val = x.val := diskHomeomorph_top _ _

-- The source topology is inferred in an importing client, for both the inverse and quotient map.
example : Continuous (diskHomeomorph (side 0)).symm := (diskHomeomorph (side 0)).symm.continuous

example : Topology.IsQuotientMap (diskHomeomorph topEnd) := (diskHomeomorph topEnd).isQuotientMap

-- A zero-radius sphere has a mark but no uncollapsed ray; the construction still works.
example (t : I) : (chordMap (⟨2, by simp⟩ : sphere (2 : ℝ) 0) (t, ⟨2, by simp⟩)).val = 2 := by
  change AffineMap.lineMap (2 : ℝ) 2 (t : ℝ) = 2
  simp

end ReducedConeTest
