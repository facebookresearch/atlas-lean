/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellAttachment
import MathlibExt.Topology.Category.TopCat.PushoutComplement

/-! # Tests of the complex projective cell attachment -/

open Projectivization Projectivization.CellAttachment CategoryTheory Limits Topology Metric Set
open scoped LinearAlgebra.Projectivization

-- In the disk model of CP¹, 1 and i are distinct boundary points with the same image.
-- No boundary point shares the image of the disk center.
example :
    let d (z : ℂ) (h : ‖z‖ ≤ 1) : closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.mpr h⟩
    let u := d 1 (by simp)
    let v := d Complex.I (by simp)
    let c := d 0 (by simp)
    u ≠ v ∧ characteristic ℂ u = characteristic ℂ v ∧ characteristic ℂ u ≠ characteristic ℂ c := by
  intro d u v c
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have e := congrArg (fun z : closedBall (0 : ℂ) 1 => z.val.im) h
    norm_num [u, v, d] at e
  · apply (characteristic_eq_iff u v).mpr
    refine Or.inr ⟨⟨1, by simp⟩, ⟨Complex.I, by simp⟩, rfl, rfl, ?_⟩
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨-Complex.I, by simp [smul_eq_mul]⟩
  · intro h
    rcases (characteristic_eq_iff u c).mp h with he | ⟨_, y, _, hy, _⟩
    · exact one_ne_zero (congrArg Subtype.val he)
    · have he := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖z.val‖) hy
      change ‖y.val‖ = ‖(0 : ℂ)‖ at he
      simp [norm_eq_of_mem_sphere y] at he

-- At the CP¹ → CP² step the new cell is a real 4-disk. Off the old skeleton its actual
-- characteristic map, restricted to that open part, is a homeomorphism.
example :
    let f := TopCat.ofHom (skeletonInclusion 2)
    ∃ (a : TopCat.diskBoundary.{0} 4 ⟶ TopCat.of (ℙ ℂ (Fin 2 → ℂ)))
      (c : TopCat.disk.{0} 4 ⟶ TopCat.of (ℙ ℂ (Fin 3 → ℂ))),
      IsPushout a (TopCat.diskBoundaryInclusion 4) f c ∧
        IsHomeomorph (((range f.hom)ᶜ).restrictPreimage c) := by
  intro f
  obtain ⟨a, c, h⟩ := exists_isPushout_diskBoundaryInclusion 2
  exact ⟨a, c, h, TopCat.isHomeomorph_restrictPreimage_compl_range_of_isPushout h
    (isCompact_range (skeletonInclusion 2).continuous).isClosed⟩
