/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels
import Mathlib.RingTheory.Flat.Basic

/-! # Checks on the specified tower, quotient norm and coefficient ideal -/

noncomputable section

open Filter SpecifiedJiangSuModelsWanted
open SpecifiedJiangSuModelsWanted.OriginalJiangSu SpecifiedJiangSuModelsWanted.ActualSpatial
open scoped ComplexOrder TensorProduct

private abbrev models := specifiedJiangSuModels.{0, 0}
private abbrev c := models.choices
private abbrev tower := models.system

example : (pair c 0).p = 2 ∧ (pair c 0).q = 3 := ⟨rfl, rfl⟩

example (a : Stage c 0) (t : Interval) :
    (tower.step 0 a).val t = stepValue c (multiplicities c (pair c 0)) a t :=
  tower.step_apply 0 a t

-- In particular the zero padding before a stage does not affect its norm.
local instance testQuotient : CStarAlgebra (FamilyQuotient c) := tower.quotientCStar

private lemma stage_norm (n : ℕ) (a : Stage c n) : ‖tower.stage n a‖ = ‖a‖ := by
  rw [tower.stage_apply, tower.norm_mk]
  apply Tendsto.limsup_eq
  apply (tendsto_const_nhds (x := ‖a‖)).congr'
  filter_upwards [eventually_ge_atTop n] with m h
  change ‖a‖ = ‖if h : n ≤ m then sequenceHom c tower.step h a else 0‖
  rw [dite_eq_left h, tower.map_norm]

example : (1 : FamilyQuotient c) ≠ 0 := by
  have h := stage_norm 1 1
  rw [map_one, norm_one (α := Stage c 1)] at h
  exact norm_pos_iff.mp (h.symm ▸ zero_lt_one : 0 < ‖(1 : FamilyQuotient c)‖)

example (n : ℕ) (a : Stage c n) : tower.stage n a ∈ tower.limitAlgebra := by
  rw [← SetLike.mem_coe, tower.limit_carrier]
  exact subset_closure ⟨n, a, rfl⟩

example : representation ℂ 1 ≠ representation ℂ 0 :=
  (models.spatial ℂ ℂ).faithful_A.ne one_ne_zero

private lemma action_faithful {A D : Type} [CStarAlgebra A] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder D] [StarOrderedRing D]
    (t : UnitalModel A D) : Function.Injective (tensorAction A D) := by
  have h := TensorProduct.map_injective_of_flat_flat (representation A).toLinearMap
    (representation D).toLinearMap t.faithful_A t.faithful_D
  exact TensorProduct.mapLCompletionLinear_injective.comp h

-- A concrete nonzero coefficient lies in the ideal, not just in the ambient model.
example : Nontrivial (NonunitalTensor (models.nonunital ℂ ℂ)) := by
  let t := models.spatial (Unitization ℂ ℂ) ℂ
  let i := models.nonunital ℂ ℂ
  let a := (Unitization.inr (1 : ℂ) : Unitization ℂ ℂ)
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (fun x : Unitization ℂ ℂ => x.snd) h
    exact one_ne_zero (α := ℂ) he
  have hm : t.left a * t.right 1 ∈ i.ideal := by
    rw [← SetLike.mem_coe, i.ideal_carrier]
    exact subset_closure (Submodule.subset_span ⟨(1, 1), rfl⟩)
  refine ⟨⟨⟨_, hm⟩, 0, fun he => ?_⟩⟩
  have hz : t.left a * t.right 1 = 0 := congrArg Subtype.val he
  rw [map_one, mul_one] at hz
  have hop : tensorAction (Unitization ℂ ℂ) ℂ (a ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
    rw [← t.left_apply, hz]
    rfl
  rw [← map_zero (tensorAction (Unitization ℂ ℂ) ℂ)] at hop
  have heq := congrArg (TensorProduct.rid ℂ (Unitization ℂ ℂ)) (action_faithful t hop)
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at heq
  exact ha heq
