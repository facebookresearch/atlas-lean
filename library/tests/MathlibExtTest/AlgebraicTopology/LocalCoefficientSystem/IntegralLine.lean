/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.IntegralLine
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-! # Sign transport on the circle -/

open CategoryTheory Function LocalCoefficientSystem.IntegralLine

noncomputable section

namespace IntegralLineTest

private abbrev Circle := AddCircle (1 : ℝ)
private abbrev G := FundamentalGroup Circle 0
private abbrev Z := ModuleCat.of ℤ ℤ
private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def parity : G →* (End Z)ˣ where
  toFun g := (-1 : (End Z)ˣ) ^ AddCircle.windingNumber g
  map_one' := by simp [AddCircle.windingNumber]
  map_mul' g h := by
    simp only [AddCircle.windingNumber, map_mul, toAdd_mul, zpow_add]

private abbrev rep : SingleObj G ⥤ ModuleCat ℤ := SingleObj.functor ((Units.coeHom _).comp parity)
private abbrev loops := LocalCoefficientSystem.basedLoopsEquivalence (0 : Circle)
private abbrev line := loops.inverse ⋙ rep
private abbrev basis0 : ℤ ≃ₗ[ℤ] line.obj (.mk (0 : Circle)) := LinearEquiv.refl ℤ ℤ

-- The transport that winds once changes sign. The unit of the chosen equivalence
-- conjugates the one-object presentation to the transport functor at the base point.
private lemma winding_one_reverses : ∃ g : G, AddCircle.windingNumber g = 1 ∧
    line.map g.toArrow (basis0 1) = -(basis0 1) := by
  let g : G := (AddCircle.windingNumberIso (0 : Circle)).symm (Multiplicative.ofAdd 1)
  have hw : AddCircle.windingNumber g = 1 := congrArg Multiplicative.toAdd
    ((AddCircle.windingNumberIso (0 : Circle)).apply_symm_apply _)
  have h : rep.map (X := SingleObj.star G) (Y := SingleObj.star G) g (1 : ℤ) = (-1 : ℤ) := by
    change ((((-1 : (End Z)ˣ) ^ AddCircle.windingNumber g : (End Z)ˣ) : End Z).asHom (1 : ℤ)) = _
    rw [hw, zpow_one]; rfl
  let a : G := loops.unitIso.hom.app (SingleObj.star G)
  have hn := loops.unitIso.hom.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
  change a * g = (show G from loops.inverse.map g.toArrow) * a at hn
  have hc : a * g = g * a := (AddCircle.windingNumberIso (0 : Circle)).injective
    (by simp only [map_mul, mul_comm])
  have he : (show G from loops.inverse.map g.toArrow) = g := mul_right_cancel (hn.symm.trans hc)
  exact ⟨g, hw, (congrArg (fun k : G => rep.map (X := SingleObj.star G)
    (Y := SingleObj.star G) k (1 : ℤ)) he).trans h⟩

-- A nonzero class of order two survives sign reversal over Z/4; no generator does.
example : (2 : ZMod 4) ∈ LinearMap.range (evaluation line (ZMod 4) basis0) ∧
    (1 : ZMod 4) ∉ LinearMap.range (evaluation line (ZMod 4) basis0) := by
  obtain ⟨g, _, hg⟩ := winding_one_reverses
  constructor
  · exact (mem_range_evaluation_iff _ _ _ _).mpr fun _ _ => by decide
  · intro h; have := (mem_range_evaluation_iff _ _ _ _).mp h g hg
    exact (by decide : (1 : ZMod 4) + 1 ≠ 0) this

-- Over Z/2 the very same integral transport admits an everywhere-generating section.
example : ∃ s : ModuleCat.sectionsSubmodule (withCoefficients line (ZMod 2)),
    ∀ y : Circle, Bijective (fun a : ZMod 2 => a • s.val (.mk y)) :=
  (exists_basis_section_iff line (ZMod 2) basis0).mpr (Or.inr (by decide))

-- The nonzero order-two value modulo four does not generate; the zero ring has a basis section.
example : ¬HasBasisSection (withCoefficients line (ZMod 4)) ∧
    HasBasisSection (withCoefficients line (ZMod 1)) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨g, _, hg⟩ := winding_one_reverses
    exact ((exists_basis_section_iff line (ZMod 4) basis0).mp ⟨s, hs⟩).elim
      (fun h => h ⟨g, hg⟩) (by decide)
  · exact (hasBasisSection_iff_integral_or_two_eq_zero line (ZMod 1) basis0).mpr
      (Or.inr (Subsingleton.elim _ _))

-- For the untwisted integral system even a non-unit coefficient extends uniquely.
example (x : Circle) :
    let K := (Functor.const (FundamentalGroupoid Circle)).obj Z
    let u : ℤ ≃ₗ[ℤ] K.obj (.mk x) := LinearEquiv.refl ℤ ℤ
    ∃! s, evaluation K ℤ u s = 6 := by
  dsimp only
  let K := (Functor.const (FundamentalGroupoid Circle)).obj Z
  let u : ℤ ≃ₗ[ℤ] K.obj (.mk x) := LinearEquiv.refl ℤ ℤ
  have h6 := (mem_range_evaluation_iff K ℤ u 6).mpr (fun _ h =>
    ((by decide : (1 : ℤ) ≠ -1) h).elim)
  obtain ⟨s, hs⟩ := h6
  exact ⟨s, hs, fun t ht => evaluation_injective K ℤ u (ht.trans hs.symm)⟩

end IntegralLineTest
