/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.FiltrationQuotient
import Mathlib.Data.ZMod.Basic

/-! # Projective filtration quotients in dimensions zero and two -/

open CategoryTheory Limits AlgebraicTopology PointedDiskQuotient Projectivization
open Projectivization.FiltrationQuotient
open scoped LinearAlgebra.Projectivization

noncomputable section
namespace ProjectiveQuotientTest

private abbrev plane := ℙ ℂ (Fin 3 → ℂ)
private abbrev vecA : Fin 3 → ℂ := ![1, 0, 0]
private abbrev vecB : Fin 3 → ℂ := ![0, 1, 0]
private abbrev vecC : Fin 3 → ℂ := ![0, 0, 1]
private abbrev vecD : Fin 3 → ℂ := ![1, 0, 1]
private def a : plane := mk ℂ vecA (fun e => one_ne_zero (congrFun e 0))
private def b : plane := mk ℂ vecB (fun e => one_ne_zero (congrFun e 1))
private def c : plane := mk ℂ vecC (fun e => one_ne_zero (congrFun e 2))
private def d : plane := mk ℂ vecD (fun e => one_ne_zero (congrFun e 2))

-- Two different lines at infinity go to the pole, whereas two distinct affine points survive.
example : a ≠ b ∧ project 2 a = project 2 b ∧ project 2 c ≠ point 2 PUnit.unit ∧
    project 2 c ≠ project 2 d := by
  have ha : project 2 a = point 2 PUnit.unit := (project_mk_eq_point_iff vecA _).mpr rfl
  have hb : project 2 b = point 2 PUnit.unit := (project_mk_eq_point_iff vecB _).mpr rfl
  have hc : project 2 c ≠ point 2 PUnit.unit := fun h =>
    one_ne_zero ((project_mk_eq_point_iff vecC _).mp h)
  refine ⟨?_, ha.trans hb.symm, hc, ?_⟩
  · intro h
    obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℂ vecA vecB _ _).mp h
    have h₀ : t * 0 = (1 : ℂ) := congrFun ht 0
    simp at h₀
  · intro h
    rcases (project_eq_iff c d).mp h with he | ⟨⟨y, hy⟩, _⟩
    · obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℂ vecD vecC _ _).mp he.symm
      have h₀ : t * 0 = (1 : ℂ) := congrFun ht 0
      simp at h₀
    · apply hc; rw [← hy]; exact ConcreteCategory.congr_hom (project_inclusion 2) y

-- In a characteristic 4-disk for CP², a boundary vector maps to the north pole;
-- the center does not. This checks the isomorphism on the actual quotient morphism.
example {att : TopCat.diskBoundary.{0} 4 ⟶ TopCat.of (ℙ ℂ (Fin 2 → ℂ))}
    {χ : TopCat.disk.{0} 4 ⟶ TopCat.of plane}
    (h : IsPushout att (TopCat.diskBoundaryInclusion 4)
      (TopCat.ofHom (CellAttachment.skeletonInclusion 2)) χ) (x : TopCat.disk.{0} 4) :
    (sphereIsoOfAttachment (n := 2) h).hom (project 2 (χ x)) = ULift.up (northPt 4) ↔
      ‖x.down.val‖ = 1 := by
  have hl := (sphereIsoOfAttachment_legs (n := 2) (a := att) (c := χ) h).2
  have e := ConcreteCategory.congr_hom hl x
  exact e.symm ▸ diskProjection_eq_north_iff 4 x

private def line : ℙ ℂ (Fin 1 → ℂ) := mk ℂ (fun _ => 1) (fun e => one_ne_zero (congrFun e 0))

-- A naive quotient of the one point CP⁰ by the empty subspace would miss the other component.
example : project 0 line ≠ point 0 PUnit.unit ∧ ¬Topology.IsQuotientMap (project 0) ∧
    Topology.IsQuotientMap (project 2) := by
  refine ⟨fun h => one_ne_zero ((project_mk_eq_point_iff (n := 0) (fun _ => 1) _).mp h), ?_, ?_⟩
  · exact fun h => (Nat.lt_irrefl 0) ((isQuotientMap_project_iff 0).mp h)
  · exact (isQuotientMap_project_iff 2).mpr (by decide)

-- The zero-dimensional layer has genuine reduced H₀. The 4-cell layer has order-four
-- classes in degree four, but its degree-two group vanishes, unlike that of CP² itself.
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev H (n k : ℕ) := reducedSingularHomology AddCommGrpCat.{0} G k (layer n)
private def bottom : H 0 0 ≅ G := homologyIso 0 0 G
private def top : H 2 4 ≅ G := homologyIso 2 4 G

example : (∃ x : H 0 0, bottom.hom x = 1) ∧
    (∃ y : H 2 4, 2 • y ≠ 0 ∧ 4 • y = 0) ∧ IsZero (H 2 2) := by
  refine ⟨⟨bottom.inv 1, Iso.inv_hom_id_apply bottom _⟩, ⟨top.inv 1, ?_, ?_⟩, ?_⟩
  · intro he
    have ht := congrArg top.hom he
    change top.hom.hom (2 • top.inv (1 : ZMod 4)) = top.hom.hom 0 at ht
    rw [map_nsmul, map_zero, Iso.inv_hom_id_apply] at ht
    exact (by decide : 2 • (1 : ZMod 4) ≠ 0) ht
  · change 4 • top.inv.hom (1 : ZMod 4) = 0
    rw [← map_nsmul, show 4 • (1 : ZMod 4) = 0 by decide, map_zero]
  · exact (isZero_zero AddCommGrpCat.{0}).of_iso (homologyIso 2 2 G)

-- Actual coefficient reduction on the layer agrees with reduction modulo two, with the
-- same top coordinate, rather than choosing new generators for each coefficient group.
example :
    let G₂ := AddCommGrpCat.of (ZMod 2)
    let reduction : G ⟶ G₂ :=
      AddCommGrpCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) _).toAddMonoidHom
    let H₄ := reducedSingularHomologyCoefficientFunctor AddCommGrpCat.{0} 4
    let z := ((topHomologyNatIso 2).app G).inv (3 : ZMod 4)
    ((topHomologyNatIso 2).app G₂).hom (((H₄.map reduction).app (layer 2)) z) =
      (1 : ZMod 2) := by
  intro G₂ reduction H₄ z
  have e := ConcreteCategory.congr_hom ((topHomologyNatIso 2).hom.naturality reduction) z
  refine e.trans ?_
  change reduction (((topHomologyNatIso 2).app G).hom (((topHomologyNatIso 2).app G).inv _)) = _
  rw [Iso.inv_hom_id_apply]
  let f := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  exact (map_natCast f 3).trans (by decide : (3 : ZMod 2) = 1)

end ProjectiveQuotientTest
