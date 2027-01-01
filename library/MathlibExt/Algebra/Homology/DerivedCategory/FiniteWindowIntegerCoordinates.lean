/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowShifts
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic.NormNum

/-!
# Integer coordinates on a genuinely unbounded finite-window example

The native zero-differential complex has ℤ in every integer degree. Its
derived object is neither bounded above nor bounded below, and every
cohomology object has a nonzero class with coordinate one. Identity
windows retain the class in degree n. A shift by s instead requires
input degree n+s; shifts ±2 exhibit wrong-window vanishing at opposite
integer thresholds while the correctly selected classes remain nonzero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.FiniteWindow.IntegerCoordinates

universe w
variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]

/-- The native complex with an integer module in every degree and every differential zero. -/
def complex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0) (by intro n; simp)

theorem complex_d (i j : ℤ) : complex.d i j = 0 := by
  simp [complex, CochainComplex.of.d] <;> rfl

def complexHomologyIso (n : ℤ) : complex.homology n ≅ ModuleCat.of ℤ ℤ :=
  (ShortComplex.HomologyData.ofZeros (complex.sc n)
    (complex_d _ _) (complex_d _ _)).left.homologyIso

def object : DerivedCategory (ModuleCat.{0} ℤ) := Q.obj complex

/-- Native localization and native zero-differential homology give the actual coordinate chart. -/
def cohomologyIso (n : ℤ) : (homologyFunctor (ModuleCat.{0} ℤ) n).obj object ≅ ModuleCat.of ℤ ℤ :=
  (homologyFunctorFactors (ModuleCat.{0} ℤ) n).app complex ≪≫ complexHomologyIso n

def degreeClass (n : ℤ) : (homologyFunctor (ModuleCat.{0} ℤ) n).obj object :=
  (cohomologyIso n).inv (1 : ℤ)

theorem degreeClass_coordinate (n : ℤ) : (cohomologyIso n).hom (degreeClass n) = (1 : ℤ) :=
  congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f (1 : ℤ)) (cohomologyIso n).inv_hom_id

theorem degreeClass_ne_zero (n : ℤ) : degreeClass n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (cohomologyIso n).hom x) h
  rw [degreeClass_coordinate, map_zero] at hv
  norm_num at hv

/-- A nonzero class one degree below each proposed lower bound rules that bound out. -/
theorem object_not_isGE (a : ℤ) : ¬ object.IsGE a := by
  intro h
  letI := h
  have hzero := DerivedCategory.isZero_of_isGE object a (a - 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hzero
  exact degreeClass_ne_zero (a - 1) (Subsingleton.elim _ _)

/-- A nonzero class one degree above each proposed upper bound rules that bound out. -/
theorem object_not_isLE (b : ℤ) : ¬ object.IsLE b := by
  intro h
  letI := h
  have hzero := DerivedCategory.isZero_of_isLE object b (b + 1) (by omega)
  letI := ModuleCat.subsingleton_of_isZero hzero
  exact degreeClass_ne_zero (b + 1) (Subsingleton.elim _ _)

def identityWindowIso (n : ℤ) : (homologyFunctor (ModuleCat.{0} ℤ) n).obj object ≅
    (homologyFunctor (ModuleCat.{0} ℤ) n).obj ((window n n).obj object) := by
  have e := canonicalIso (𝟭 (DerivedCategory (ModuleCat.{0} ℤ))) 0 0 n object
  simp only [CategoryTheory.Functor.id_obj, sub_zero] at e
  exact e

def identityWindowClass (n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).obj ((window n n).obj object) :=
  (identityWindowIso n).hom (degreeClass n)

theorem identityWindowClass_readback (n : ℤ) :
    (identityWindowIso n).inv (identityWindowClass n) = degreeClass n :=
  congrArg (fun f => f (degreeClass n)) (identityWindowIso n).hom_inv_id

theorem identityWindowClass_ne_zero (n : ℤ) : identityWindowClass n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (identityWindowIso n).inv x) h
  rw [identityWindowClass_readback, map_zero] at hv
  exact degreeClass_ne_zero n hv

private theorem window_isLE (a b : ℤ) : ((window a b).obj object).IsLE b := by
  change TStructure.t.IsLE
    ((TStructure.t.truncLE b).obj ((TStructure.t.truncGE a).obj object)) b
  exact TStructure.t.isLE_truncLE_obj ((TStructure.t.truncGE a).obj object) b b le_rfl

private theorem window_isGE (a b : ℤ) : ((window a b).obj object).IsGE a := by
  change TStructure.t.IsGE
    ((TStructure.t.truncLE b).obj ((TStructure.t.truncGE a).obj object)) a
  haveI : TStructure.t.IsGE ((TStructure.t.truncGE a).obj object) a :=
    TStructure.t.isGE_truncGE_obj object a a le_rfl
  infer_instance

/-- Cutting the upper endpoint one degree too early really kills Hⁿ. -/
theorem identity_wrong_upper_isZero (n : ℤ) :
    IsZero ((homologyFunctor (ModuleCat.{0} ℤ) n).obj ((window n (n - 1)).obj object)) :=
  DerivedCategory.isZero_of_isLE _ (n - 1) n (by omega) (hX := window_isLE n (n - 1))

/-- Cutting the lower endpoint one degree too late also really kills Hⁿ. -/
theorem identity_wrong_lower_isZero (n : ℤ) :
    IsZero ((homologyFunctor (ModuleCat.{0} ℤ) n).obj ((window (n + 1) (n + 1)).obj object)) :=
  DerivedCategory.isZero_of_isGE _ (n + 1) n (by omega) (hX := window_isGE (n + 1) (n + 1))

/-- The native shift sequence records the actual input degree n+s. -/
def shiftedCohomologyIso (s n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) s).obj object) ≅
      ModuleCat.of ℤ ℤ :=
  ((homologyFunctor (ModuleCat.{0} ℤ) 0).shiftIso s n (n + s) (by omega)).app object ≪≫
    cohomologyIso (n + s)

def shiftedClass (s n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) s).obj object) :=
  (shiftedCohomologyIso s n).inv (1 : ℤ)

theorem shiftedClass_coordinate (s n : ℤ) :
    (shiftedCohomologyIso s n).hom (shiftedClass s n) = (1 : ℤ) :=
  congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f (1 : ℤ))
    (shiftedCohomologyIso s n).inv_hom_id

theorem shiftedClass_ne_zero (s n : ℤ) : shiftedClass s n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (shiftedCohomologyIso s n).hom x) h
  rw [shiftedClass_coordinate, map_zero] at hv
  norm_num at hv

/-- Structural shift amplitude selects the correct singleton window [n+s,n+s]. -/
def shiftedWindowIso (s n : ℤ) :
    (homologyFunctor (ModuleCat.{0} ℤ) n).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) s).obj object) ≅
        (homologyFunctor (ModuleCat.{0} ℤ) n).obj
          ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) s).obj
            ((window (n + s) (n + s)).obj object)) :=
  outputShiftComparisonIso (𝟭 (DerivedCategory (ModuleCat.{0} ℤ))) 0 0 s n (n + s) (n + s)
    (by simp) (by simp) object

def shiftedWindowClass (s n : ℤ) := (shiftedWindowIso s n).hom (shiftedClass s n)

theorem shiftedWindowClass_ne_zero (s n : ℤ) : shiftedWindowClass s n ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (shiftedWindowIso s n).inv x) h
  have hr := congrArg (fun f => f (shiftedClass s n)) (shiftedWindowIso s n).hom_inv_id
  change (shiftedWindowIso s n).inv (shiftedWindowClass s n) = shiftedClass s n at hr
  rw [hr, map_zero] at hv
  exact shiftedClass_ne_zero s n hv

/-- For shift +2 and output -1, using input -1 instead of +1 kills the value. -/
theorem shift_two_wrong_window_isZero : IsZero ((homologyFunctor (ModuleCat.{0} ℤ) (-1)).obj
    ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) (2 : ℤ)).obj
      ((window (-1) (-1)).obj object))) := by
  let W : DerivedCategory (ModuleCat.{0} ℤ) := (window (-1) (-1)).obj object
  haveI : W.IsLE (-1) := window_isLE (-1) (-1)
  have h := TStructure.t.isLE_shift W (-1) (2 : ℤ) (-3) (by decide)
  exact DerivedCategory.isZero_of_isLE _ (-3) (-1) (by decide) (hX := h)

/-- For shift -2 and output +1, using input +1 instead of -1 kills the value. -/
theorem shift_neg_two_wrong_window_isZero : IsZero ((homologyFunctor (ModuleCat.{0} ℤ) 1).obj
    ((shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) (-2 : ℤ)).obj
      ((window 1 1).obj object))) := by
  let W : DerivedCategory (ModuleCat.{0} ℤ) := (window 1 1).obj object
  haveI : W.IsGE 1 := window_isGE 1 1
  have h := TStructure.t.isGE_shift W 1 (-2 : ℤ) 3 (by decide)
  exact DerivedCategory.isZero_of_isGE _ 3 1 (by decide) (hX := h)

end DerivedCategory.FiniteWindow.IntegerCoordinates
