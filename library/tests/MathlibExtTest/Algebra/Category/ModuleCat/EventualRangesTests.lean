/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.EventualRanges
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.NormNum

/-!
# A non-surjective integer tower and its eventual-image limit

Every step sends the lifted integer pair (a, b) to (a, 0). Thus every step is
non-surjective, while the eventual image is the first axis and is nonzero.
The native sequence constructor supplies the diagram on the opposite natural numbers.

The index objects are lifted to universe one, their arrows remain in universe zero,
and the integer-pair modules are lifted to universe two. A coherent first-axis cone
constructs a point of the chosen limit by the native universal property. The eventual
image limit comparison preserves its coordinates, and doubling gives a nonidentity
naturality square whose two routes both have first coordinate two.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace EventualRangesTests

attribute [local instance] CategoryTheory.uliftCategory

private abbrev J := ULift.{1} ℕᵒᵖ
private abbrev Carrier := ULift.{2} (ℤ × ℤ)
private abbrev Axis := ULift.{2} ℤ
private abbrev term : ModuleCat.{2} ℤ := ModuleCat.of ℤ Carrier
private abbrev axis : ModuleCat.{2} ℤ := ModuleCat.of ℤ Axis
private abbrev node (n : ℕ) : J := ULift.up (Opposite.op n)

private def dropSecond : term ⟶ term :=
  ModuleCat.ofHom
    { toFun := fun x => ULift.up (x.down.1, 0)
      map_add' := by
        intro x y
        apply ULift.ext
        apply Prod.ext <;> simp
      map_smul' := by
        intro r x
        apply ULift.ext
        apply Prod.ext <;> simp }

private def includeAxis : axis ⟶ term :=
  ModuleCat.ofHom
    { toFun := fun x => ULift.up (x.down, 0)
      map_add' := by
        intro x y
        apply ULift.ext
        apply Prod.ext <;> simp
      map_smul' := by
        intro r x
        apply ULift.ext
        apply Prod.ext <;> simp }

private abbrev smallTower : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ :=
  Functor.ofOpSequence (X := fun _ => term) (fun _ => dropSecond)

private abbrev tower : J ⥤ ModuleCat.{2} ℤ :=
  (CategoryTheory.ULift.downFunctor : J ⥤ ℕᵒᵖ) ⋙ smallTower

private def step (n : ℕ) : node (n + 1) ⟶ node n :=
  (homOfLE (n.le_add_right 1)).op

private lemma tower_map_step (n : ℕ) : tower.map (step n) = dropSecond := by
  change smallTower.map (homOfLE (n.le_add_right 1)).op = dropSecond
  exact Functor.ofOpSequence_map_homOfLE_succ
    (X := fun _ : ℕ => term) (fun _ => dropSecond) n

private def smallAxisCone : Cone smallTower where
  pt := axis
  π := NatTrans.ofOpSequence (fun _ => includeAxis) (by
    intro n
    simp only [Functor.ofOpSequence_map_homOfLE_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change includeAxis.hom x = dropSecond.hom (includeAxis.hom x)
    rfl)

private abbrev axisCone : Cone tower :=
  Cone.whisker (CategoryTheory.ULift.downFunctor : J ⥤ ℕᵒᵖ) smallAxisCone

private lemma axis_mem (j : J) (z : ℤ) :
    (ULift.up (z, 0) : Carrier) ∈ ModuleCat.eventualRange tower j := by
  apply (ModuleCat.mem_eventualRange_iff tower j _).mpr
  apply (Functor.mem_eventualRange_iff (tower ⋙ forget (ModuleCat.{2} ℤ))).mpr
  intro i f
  refine ⟨ULift.up (z, 0), ?_⟩
  have h := ConcreteCategory.congr_hom (axisCone.π.naturality f) (ULift.up z)
  change (ULift.up (z, 0) : Carrier) =
    (tower.map f).hom (ULift.up (z, 0)) at h
  exact h.symm

private lemma eventualRange_iff (j : J) (x : Carrier) :
    x ∈ ModuleCat.eventualRange tower j ↔ x.down.2 = 0 := by
  constructor
  · intro hx
    change x ∈ ModuleCat.eventualRange tower (node j.down.unop) at hx
    obtain ⟨y, hy⟩ :=
      (Functor.mem_eventualRange_iff (tower ⋙ forget (ModuleCat.{2} ℤ))).mp hx
        (step j.down.unop)
    change (tower.map (step j.down.unop)).hom y = x at hy
    rw [tower_map_step] at hy
    have h := congrArg (fun v : Carrier => v.down.2) hy
    change (0 : ℤ) = x.down.2 at h
    exact h.symm
  · intro hx
    have h : (ULift.up (x.down.1, 0) : Carrier) = x := by
      apply ULift.ext
      apply Prod.ext
      · rfl
      · exact hx.symm
    rw [← h]
    exact axis_mem j x.down.1

private lemma dropSecond_range_iff (x : Carrier) :
    x ∈ Set.range dropSecond.hom ↔ x.down.2 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    refine ⟨x, ?_⟩
    apply ULift.ext
    apply Prod.ext
    · rfl
    · exact hx.symm

private lemma tower_mittagLeffler :
    (tower ⋙ forget (ModuleCat.{2} ℤ)).IsMittagLeffler := by
  apply (Functor.isMittagLeffler_iff_eventualRange _).mpr
  intro j
  refine ⟨node (j.down.unop + 1), step j.down.unop, ?_⟩
  ext x
  change (show Carrier from x) ∈ ModuleCat.eventualRange tower j ↔
    (show Carrier from x) ∈ Set.range (tower.map (step j.down.unop)).hom
  rw [tower_map_step]
  exact (eventualRange_iff j (show Carrier from x)).trans
    (dropSecond_range_iff (show Carrier from x)).symm

private def point (z : ℤ) : ↑(limit (C := ModuleCat.{2} ℤ) tower) :=
  (limit.lift tower axisCone).hom (ULift.up z)

private lemma point_projection (z : ℤ) (j : J) :
    (limit.π tower j).hom (point z) = (ULift.up (z, 0) : Carrier) := by
  have h := ConcreteCategory.congr_hom (limit.lift_π axisCone j) (ULift.up z)
  exact h

private def rangePoint (z : ℤ) :
    ↑(limit (C := ModuleCat.{2} ℤ) (ModuleCat.eventualRanges tower)) :=
  (limit.lift (ModuleCat.eventualRanges tower)
    (ModuleCat.eventualRangesLimitCone tower)).hom (point z)

private lemma rangePoint_projection (z : ℤ) (j : J) :
    ((limit.π (ModuleCat.eventualRanges tower) j).hom (rangePoint z) :
      ModuleCat.eventualRange tower j).val = (ULift.up (z, 0) : Carrier) := by
  have h := ConcreteCategory.congr_hom
    (limit.lift_π (ModuleCat.eventualRangesLimitCone tower) j) (point z)
  have hv := congrArg (fun y : ModuleCat.eventualRange tower j => y.val) h
  change ((limit.π (ModuleCat.eventualRanges tower) j).hom (rangePoint z) :
      ModuleCat.eventualRange tower j).val = (limit.π tower j).hom (point z) at hv
  exact hv.trans (point_projection z j)

private lemma comparison_projection (z : ℤ) (j : J) :
    (limit.π tower j).hom
      ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint z)) =
        (ULift.up (z, 0) : Carrier) := by
  have h := ConcreteCategory.congr_hom
    (ModuleCat.eventualRangesLimitIso_hom_π tower j) (rangePoint z)
  change (limit.π tower j).hom
      ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint z)) =
    ((limit.π (ModuleCat.eventualRanges tower) j).hom (rangePoint z) :
      ModuleCat.eventualRange tower j).val at h
  exact h.trans (rangePoint_projection z j)

private def twice : term ⟶ term :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : Carrier →ₗ[ℤ] Carrier))

private def smallDoubling : smallTower ⟶ smallTower :=
  NatTrans.ofOpSequence (fun _ => twice) (by
    intro n
    simp only [Functor.ofOpSequence_map_homOfLE_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℤ) • dropSecond.hom x = dropSecond.hom ((2 : ℤ) • x)
    exact (dropSecond.hom.map_smul (2 : ℤ) x).symm)

private abbrev doubling : tower ⟶ tower :=
  Functor.whiskerLeft (CategoryTheory.ULift.downFunctor : J ⥤ ℕᵒᵖ) smallDoubling

private lemma doubling_apply (j : J) (x : Carrier) :
    (doubling.app j).hom x = (2 : ℤ) • x := rfl

private lemma naturality_on_point :
    (ModuleCat.eventualRangesLimitIso tower).hom.hom
        ((limMap (ModuleCat.eventualRangesMap doubling)).hom (rangePoint 1)) =
      (limMap doubling).hom
        ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint 1)) := by
  exact ConcreteCategory.congr_hom
    (ModuleCat.eventualRangesLimitIso_naturality doubling) (rangePoint 1)

private lemma naturality_projection (j : J) :
    (limit.π tower j).hom
      ((ModuleCat.eventualRangesLimitIso tower).hom.hom
        ((limMap (ModuleCat.eventualRangesMap doubling)).hom (rangePoint 1))) =
      (ULift.up (2, 0) : Carrier) := by
  rw [naturality_on_point]
  have h := ConcreteCategory.congr_hom (limMap_π doubling j)
    ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint 1))
  change (limit.π tower j).hom
      ((limMap doubling).hom
        ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint 1))) =
    (doubling.app j).hom
      ((limit.π tower j).hom
        ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint 1))) at h
  rw [comparison_projection 1 j, doubling_apply] at h
  refine h.trans ?_
  apply ULift.ext
  apply Prod.ext <;> norm_num

example : IsCofiltered J := inferInstance

example : HasLimit tower := inferInstance

example : HasLimit (ModuleCat.eventualRanges tower) := inferInstance

example (n : ℕ) : ¬ Function.Surjective (tower.map (step n)).hom := by
  intro hs
  obtain ⟨x, hx⟩ := hs (ULift.up (0, 1))
  rw [tower_map_step] at hx
  have h := congrArg (fun y : Carrier => y.down.2) hx
  change (0 : ℤ) = 1 at h
  exact (by decide : (0 : ℤ) ≠ 1) h

example : (ULift.up (7, 0) : Carrier) ∈ ModuleCat.eventualRange tower (node 4) :=
  axis_mem (node 4) 7

example : (ULift.up (0, 1) : Carrier) ∉ ModuleCat.eventualRange tower (node 4) := by
  rw [eventualRange_iff]
  exact (by decide : (1 : ℤ) ≠ 0)

example : Epi ((ModuleCat.eventualRanges tower).map (step 0)) :=
  (ModuleCat.epi_iff_surjective _).mpr
    ((tower ⋙ forget (ModuleCat.{2} ℤ)).surjective_toEventualRanges tower_mittagLeffler (step 0))

example : (point 1 : ↑(limit (C := ModuleCat.{2} ℤ) tower)) ≠ 0 := by
  intro h
  have hp := congrArg
    (fun x : ↑(limit (C := ModuleCat.{2} ℤ) tower) =>
      ((limit.π tower (node 0)).hom x).down.1) h
  rw [point_projection, map_zero] at hp
  change (1 : ℤ) = 0 at hp
  exact (by decide : (1 : ℤ) ≠ 0) hp

example :
    (limit.π tower (node 3)).hom
      ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint 1)) =
      (ULift.up (1, 0) : Carrier) :=
  comparison_projection 1 (node 3)

example :
    (((ModuleCat.eventualRangesFunctor (R := ℤ) (J := J)).map doubling).app (node 0)).hom
      (⟨ULift.up (1, 0), axis_mem (node 0) 1⟩ : ModuleCat.eventualRange tower (node 0)) =
    (⟨ULift.up (2, 0), axis_mem (node 0) 2⟩ : ModuleCat.eventualRange tower (node 0)) := by
  apply Subtype.ext
  change Subtype.val
      (show ModuleCat.eventualRange tower (node 0) from
        ((ModuleCat.eventualRangesMap doubling).app (node 0)).hom
          (⟨ULift.up (1, 0), axis_mem (node 0) 1⟩ :
            ModuleCat.eventualRange tower (node 0))) = (ULift.up (2, 0) : Carrier)
  rw [ModuleCat.eventualRangesMap_app_val, doubling_apply]
  apply ULift.ext
  apply Prod.ext <;> norm_num

example :
    (ModuleCat.eventualRangesLimitIso tower).hom.hom
        ((limMap (ModuleCat.eventualRangesMap doubling)).hom (rangePoint 1)) =
      (limMap doubling).hom
        ((ModuleCat.eventualRangesLimitIso tower).hom.hom (rangePoint 1)) :=
  naturality_on_point

example :
    (((limit.π tower (node 0)).hom
      ((ModuleCat.eventualRangesLimitIso tower).hom.hom
        ((limMap (ModuleCat.eventualRangesMap doubling)).hom (rangePoint 1)))).down).1 = 2 := by
  rw [naturality_projection]

end EventualRangesTests
