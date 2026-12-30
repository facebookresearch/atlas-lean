/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowCoefficientComplex
public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowShifts

/-!
# Shifted finite-window coefficient coordinates

For the genuinely unbounded coefficient complex, Hⁿ(K[s]) is the
original coefficient module in input degree n+s. The actual singleton
window [n+s,n+s] has the same coordinates, naturally in all coefficient
maps. The native output-shift square identifies this chart with the
earned window comparison rather than assuming a truncation interchange.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DerivedCategory.FiniteWindow.CoefficientComplex

variable {R : Type u} [Ring R]
variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- Native shift cohomology computes the original input-degree coefficient. -/
def shiftedCohomologyIso (M : ModuleCat.{v} R) (s n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{v} R)) s).obj (object M)) ≅ M :=
  ((homologyFunctor (ModuleCat.{v} R) 0).shiftIso s n (n + s) (by omega)).app (object M) ≪≫
    cohomologyIso M (n + s)

/-- The actual shifted singleton-window object has the same original coefficient chart. -/
def shiftedWindowCohomologyIso (M : ModuleCat.{v} R) (s n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{v} R)) s).obj
        ((window (n + s) (n + s)).obj (object M))) ≅ M :=
  ((homologyFunctor (ModuleCat.{v} R) 0).shiftIso s n (n + s) (by omega)).app
    ((window (n + s) (n + s)).obj (object M)) ≪≫ windowCohomologyIso M (n + s)

@[reassoc]
theorem shiftedWindowCohomologyIso_naturality {M N : ModuleCat.{v} R} (f : M ⟶ N) (s n : ℤ) :
    (homologyFunctor (ModuleCat.{v} R) n).map
      ((shiftFunctor (DerivedCategory (ModuleCat.{v} R)) s).map
        ((window (n + s) (n + s)).map (objectMap f))) ≫
        (shiftedWindowCohomologyIso N s n).hom =
      (shiftedWindowCohomologyIso M s n).hom ≫ f := by
  let S := shiftFunctor (DerivedCategory (ModuleCat.{v} R)) s
  let H := homologyFunctor (ModuleCat.{v} R) n
  let H' := homologyFunctor (ModuleCat.{v} R) (n + s)
  let W := window (C := ModuleCat.{v} R) (n + s) (n + s)
  let K := W.obj (object M)
  let L := W.obj (object N)
  let u : K ⟶ L := W.map (objectMap f)
  let shift := (homologyFunctor (ModuleCat.{v} R) 0).shiftIso s n (n + s) (by omega)
  let shiftM : H.obj (S.obj K) ⟶ H'.obj K := (shift.app K).hom
  let shiftN : H.obj (S.obj L) ⟶ H'.obj L := (shift.app L).hom
  let readM : H'.obj K ⟶ M := (windowCohomologyIso M (n + s)).hom
  let readN : H'.obj L ⟶ N := (windowCohomologyIso N (n + s)).hom
  have hShift : H.map (S.map u) ≫ shiftN = shiftM ≫ H'.map u :=
    shift.hom.naturality u
  have hWindow : H'.map u ≫ readN = readM ≫ f :=
    windowCohomologyIso_naturality f (n + s)
  change H.map (S.map u) ≫ (shiftN ≫ readN) = (shiftM ≫ readM) ≫ f
  calc
    _ = (H.map (S.map u) ≫ shiftN) ≫ readN := (Category.assoc _ _ _).symm
    _ = (shiftM ≫ H'.map u) ≫ readN :=
      congrArg (fun k : H.obj (S.obj K) ⟶ H'.obj L => k ≫ readN) hShift
    _ = shiftM ≫ (H'.map u ≫ readN) := Category.assoc _ _ _
    _ = shiftM ≫ (readM ≫ f) := congrArg (fun k : H'.obj K ⟶ N => shiftM ≫ k) hWindow
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual shift-window comparison preserves the original coefficient coordinates. -/
theorem shiftedComparison_coordinates (M : ModuleCat.{v} R) (s n : ℤ) :
    (outputShiftComparisonIso (𝟭 (DerivedCategory (ModuleCat.{v} R))) 0 0 s n (n + s) (n + s)
      (by simp) (by simp) (object M)).hom ≫ (shiftedWindowCohomologyIso M s n).hom =
        (shiftedCohomologyIso M s n).hom := by
  let I := 𝟭 (DerivedCategory (ModuleCat.{v} R))
  let S := shiftFunctor (DerivedCategory (ModuleCat.{v} R)) s
  let H := homologyFunctor (ModuleCat.{v} R) n
  let H' := homologyFunctor (ModuleCat.{v} R) (n + s)
  let K := object M
  let W := (window (n + s) (n + s)).obj K
  let shift := (homologyFunctor (ModuleCat.{v} R) 0).shiftIso s n (n + s) (by omega)
  let shiftK : H.obj (S.obj K) ⟶ H'.obj K := (shift.app K).hom
  let shiftW : H.obj (S.obj W) ⟶ H'.obj W := (shift.app W).hom
  let read : H'.obj K ⟶ M := (cohomologyIso M (n + s)).hom
  let ordinary : H'.obj K ≅ H'.obj W :=
    comparisonIso I 0 0 (n + s) (n + s) (n + s) (by simp) (by simp) K
  let shifted : H.obj (S.obj K) ≅ H.obj (S.obj W) :=
    outputShiftComparisonIso I 0 0 s n (n + s) (n + s) (by simp) (by simp) K
  have h : shiftK ≫ ordinary.hom = shifted.hom ≫ shiftW :=
    comparisonIso_outputShift I 0 0 s n (n + s) (n + s) (by simp) (by simp) K
  change shifted.hom ≫ (shiftW ≫ (ordinary.inv ≫ read)) = shiftK ≫ read
  calc
    _ = (shifted.hom ≫ shiftW) ≫ ordinary.inv ≫ read := (Category.assoc _ _ _).symm
    _ = (shiftK ≫ ordinary.hom) ≫ ordinary.inv ≫ read :=
      congrArg (fun k : H.obj (S.obj K) ⟶ H'.obj W => k ≫ ordinary.inv ≫ read) h.symm
    _ = shiftK ≫ (ordinary.hom ≫ ordinary.inv ≫ read) := Category.assoc _ _ _
    _ = _ := congrArg (fun k : H'.obj K ⟶ M => shiftK ≫ k) (ordinary.hom_inv_id_assoc read)

def shiftedWindowClass (M : ModuleCat.{v} R) (s n : ℤ) (x : M) :
    (homologyFunctor (ModuleCat.{v} R) n).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{v} R)) s).obj
        ((window (n + s) (n + s)).obj (object M))) := (shiftedWindowCohomologyIso M s n).inv x

theorem shiftedWindowClass_coordinate (M : ModuleCat.{v} R) (s n : ℤ) (x : M) :
    (shiftedWindowCohomologyIso M s n).hom (shiftedWindowClass M s n x) = x :=
  congrArg (fun f : M ⟶ M => f x) (shiftedWindowCohomologyIso M s n).inv_hom_id

theorem shiftedWindowClass_eq_zero_iff (M : ModuleCat.{v} R) (s n : ℤ) (x : M) :
    shiftedWindowClass M s n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun z => (shiftedWindowCohomologyIso M s n).hom z) h
    simpa only [shiftedWindowClass_coordinate, map_zero] using hv
  · intro h
    rw [shiftedWindowClass, h, map_zero]

/-- Every original coefficient map still acts literally in the correctly translated window. -/
theorem shiftedWindowClass_map {M N : ModuleCat.{v} R} (f : M ⟶ N) (s n : ℤ) (x : M) :
    (homologyFunctor (ModuleCat.{v} R) n).map
      ((shiftFunctor (DerivedCategory (ModuleCat.{v} R)) s).map
        ((window (n + s) (n + s)).map (objectMap f))) (shiftedWindowClass M s n x) =
        shiftedWindowClass N s n (f x) := by
  apply (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono (shiftedWindowCohomologyIso N s n).hom)
  have h := congrArg (fun k => k (shiftedWindowClass M s n x))
    (shiftedWindowCohomologyIso_naturality f s n)
  simpa only [ModuleCat.comp_apply, shiftedWindowClass_coordinate] using h

end DerivedCategory.FiniteWindow.CoefficientComplex
