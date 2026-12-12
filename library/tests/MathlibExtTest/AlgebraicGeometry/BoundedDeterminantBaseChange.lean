/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange
import Mathlib.Data.ZMod.Basic

/-! The identity preserves all degrees, but extension to the zero ring can lose all of them. -/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
open MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules
open MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange

private theorem memDegrees {R : CommRingCat} (C : Complex R) (i : ℤ) :
    i ∈ degrees R C ↔ ¬ IsZero (C.cochain.X i) := by
  classical
  simp [degrees, support]

example {R : CommRingCat.{0}} (C : Complex R) :
    degrees R (scalarPresentation (𝟙 R) C).target = degrees R C := by
  let D := scalarPresentation (𝟙 R) C
  apply List.SortedLT.eq_of_mem_iff (support_finite R D.target).toFinset.sortedLT_sort
    (support_finite R C).toFinset.sortedLT_sort
  intro i
  change (i ∈ degrees R D.target) ↔ (i ∈ degrees R C)
  rw [memDegrees, memDegrees]
  let e : D.target.cochain.X i ≅ C.cochain.X i :=
    (HomologicalComplex.eval _ _ i).mapIso D.cochain ≪≫
      (ModuleCat.extendScalarsId R).app (C.cochain.X i)
  exact not_congr e.isZero_iff

private def oneTerm : Complex (CommRingCat.of ℤ) where
  cochain := { X := fun i ↦ ModuleCat.of ℤ (Fin (if i = (0 : ℤ) then 1 else 0) → ℤ)
               d := fun _ _ ↦ 0
               shape := fun _ _ _ ↦ rfl
               d_comp_d' := fun _ _ _ _ _ ↦ zero_comp }
  finite i := by dsimp; infer_instance
  projective i := by dsimp; infer_instance
  bounded := by
    refine ⟨0, 0, fun i hi ↦ ?_⟩
    have h : i ≠ 0 := by omega
    change IsZero (ModuleCat.of ℤ (Fin (if i = (0 : ℤ) then 1 else 0) → ℤ))
    have width_zero : (if i = (0 : ℤ) then 1 else 0 : ℕ) = 0 := by simp [h]
    rw [width_zero]
    exact ModuleCat.isZero_of_subsingleton _

private theorem sourceHasTerm : (0 : ℤ) ∈ degrees (CommRingCat.of ℤ) oneTerm := by
  rw [memDegrees]
  intro hz
  have hs := ModuleCat.subsingleton_of_isZero hz
  change Subsingleton (Fin (if (0 : ℤ) = 0 then 1 else 0) → ℤ) at hs
  have h := hs.elim (fun _ ↦ (0 : ℤ)) (fun _ ↦ (1 : ℤ))
  exact zero_ne_one (congrFun h ⟨0, by decide⟩)

private abbrev toZero : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 1) :=
  CommRingCat.ofHom (Int.castRingHom (ZMod 1))

example : degrees (CommRingCat.of (ZMod 1)) (scalarPresentation toZero oneTerm).target = [] ∧
    (0 : ℤ) ∈ degrees (CommRingCat.of ℤ) oneTerm := by
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_, sourceHasTerm⟩
  intro i
  rw [memDegrees, not_not]
  let M := (scalarPresentation toZero oneTerm).target.cochain.X i
  let : Subsingleton M := Module.subsingleton (ZMod 1) M
  exact ModuleCat.isZero_of_subsingleton M

-- Over the identity ring map, the degree-zero comparison of the one-term integer complex fixes the
-- generator `1 ⊗ (1)` of `ℤ ⊗ ℤ`, as it fixes every element: it is the identity, not another
-- automorphism such as negation.
example (x : (scalarComplex (𝟙 (CommRingCat.of ℤ)) oneTerm.cochain).X 0) :
    ((scalarPresentation (𝟙 (CommRingCat.of ℤ)) oneTerm).cochain.hom.f 0) x = x :=
  scalarPresentation_cochain_apply _ _ 0 x
