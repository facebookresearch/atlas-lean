/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.CellularExtension

/-!
# Tests of cellwise extension
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra TopCat TopCat.RelativeCWComplex

namespace MathlibExtTest.CellularExtension

universe u

-- Attaching a single interval along its endpoints, with the identity attaching map, is an
-- actual one-cell layer. Distinct labels in a discrete target obstruct extension.
private noncomputable def intervalLayer :
    AttachCells.{0} (basicCell 1) (diskBoundaryInclusion.{0} 1) where
  ι := Unit
  π := id
  cofan₁ := Cofan.mk _ (fun _ ↦ 𝟙 _)
  cofan₂ := Cofan.mk _ (fun _ ↦ 𝟙 _)
  isColimit₁ := Cofan.isColimitMkOfUnique (Iso.refl _) Unit
  isColimit₂ := Cofan.isColimitMkOfUnique (Iso.refl _) Unit
  m := diskBoundaryInclusion 1
  hm := fun _ ↦ by simp [basicCell]
  g₁ := 𝟙 _
  g₂ := 𝟙 _
  isPushout := IsPushout.of_id_fst

private noncomputable def labels : diskBoundary.{0} 1 ⟶ TopCat.of Bool :=
  TopCat.ofHom (ContinuousMap.ofClass AlgebraicTopology.sphereZeroHomeoBool)

private theorem not_extend_labels : ¬ ∃ g, diskBoundaryInclusion 1 ≫ g = labels := by
  rw [exists_extension_diskOne_iff]
  intro h
  have he := AlgebraicTopology.joined_eq_of_totallyDisconnected h
  change AlgebraicTopology.sphereZeroHomeoBool.{0} (ULift.up (AlgebraicTopology.southPt 0)) =
    AlgebraicTopology.sphereZeroHomeoBool.{0} (ULift.up (AlgebraicTopology.northPt 0)) at he
  simp at he

example : ¬ ∀ j : intervalLayer.ι, ∃ d : disk 1 ⟶ TopCat.of Bool,
    diskBoundaryInclusion 1 ≫ d = intervalLayer.cofan₁.inj j ≫ intervalLayer.g₁ ≫ labels :=
  fun h ↦ not_extend_labels ((exists_extension_attachCells_iff intervalLayer labels).mpr h)

-- Once a filling on the disk is prescribed, the glued extension agrees with its interior
-- values, not just with the two endpoint values.
example {Y : TopCat.{0}} (d : disk 1 ⟶ Y) : ∃! g : disk 1 ⟶ Y,
    diskBoundaryInclusion 1 ≫ g = diskBoundaryInclusion 1 ≫ d ∧
      ∀ j : intervalLayer.ι, intervalLayer.cell j ≫ g = d := by
  apply existsUnique_extension_with_cells intervalLayer _ (fun _ ↦ d)
  intro j; change _ = 𝟙 _ ≫ 𝟙 _ ≫ _; simp

-- Without specified fillers uniqueness is false: on a disk, zero and the radial tent have
-- exactly the same boundary values but differ at the center.
example : ∃ d₀ d₁ : disk.{0} 1 ⟶ TopCat.of ℝ,
    diskBoundaryInclusion 1 ≫ d₀ = diskBoundaryInclusion 1 ≫ d₁ ∧ d₀ ≠ d₁ := by
  let d : disk.{0} 1 ⟶ TopCat.of ℝ := TopCat.ofHom (⟨fun z ↦ 1 - ‖z.down.val‖,
    continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_uliftDown))⟩ :
      C(disk 1, ℝ))
  refine ⟨TopCat.const 0, d, ?_, ?_⟩
  · ext z; change (0 : ℝ) = 1 - ‖z.down.val‖
    rw [mem_sphere_zero_iff_norm.mp z.down.2, sub_self]
  · intro he
    let z : disk.{0} 1 := ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hz := ConcreteCategory.congr_hom he z
    change (0 : ℝ) = 1 - ‖(0 : EuclideanSpace ℝ (Fin 1))‖ at hz
    norm_num at hz

-- If the pair only adds vertices and edges, no assumption on positive homotopy groups is needed.
example {A X Y : TopCat.{u}} {i : A ⟶ X} (c : RelativeCWComplex i) [PathConnectedSpace Y]
    (hdim : ∀ γ : c.Cells, γ.j ≤ 1) (f : A ⟶ Y) : ∃ g : X ⟶ Y, i ≫ g = f :=
  c.exists_extension_of_pathConnected f (fun γ h ↦ (by have := hdim γ; omega : False).elim)

-- In a presentation with no relative cells, even the empty target is allowed.
example {A X Y : TopCat.{u}} {i : A ⟶ X} (c : RelativeCWComplex i) [IsEmpty c.Cells]
    (f : A ⟶ Y) : ∃ g : X ⟶ Y, i ≫ g = f := c.exists_extension_of_disk_fillings f isEmptyElim

end MathlibExtTest.CellularExtension
