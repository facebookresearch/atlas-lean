/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovSupport
import Mathlib.Tactic

/-!
# Finite upper truncations of the actual right-derived target

In degree `n`, the native inclusion `τ^{<q}X → X` becomes an isomorphism
after the actual right-derived functor and homology whenever `n < q`.
The original truncation triangle has its third object in degrees at least
`q`; left t-exactness makes the two relevant terms in its homology sequence
zero. This proves the comparison from the actual native triangle.

The comparison is natural in the original input. For an input bounded
below by `a`, the same truncation is zero for `q ≤ a`. These give genuine
finite endpoints for the original truncation-image filtration.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The original native upper-truncation inclusion, after the actual
right-derived functor and original degree-n homology. -/
def nativeRightDerivedPostnikovTruncLTMap
    (X : DerivedCategory.Plus C) (q n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).obj X)) ⟶
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj X) :=
  (DerivedCategory.Plus.homologyFunctor D n).map
    (F.rightDerivedFunctorPlus.map
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι q).app X))

/-- The actual truncation triangle makes the degree-n comparison an
isomorphism once its original cutoff is above n. -/
theorem nativeRightDerivedPostnikovTruncLTMap_isIso
    (X : DerivedCategory.Plus C) (q n : ℤ) (hnq : n < q) :
    IsIso (nativeRightDerivedPostnikovTruncLTMap F X q n) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := nativeRightDerivedPostnikovHomologicalFunctor F
  letI : H.ShiftSequence ℤ := nativeRightDerivedPostnikovShiftSequence F
  let T := (t.triangleLTGE q).obj X
  have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
    t.triangleLTGE_distinguished q X
  have hz : IsZero ((H.shift n).obj T.obj₃) :=
    F.isZero_rightDerivedFunctorPlus_homology_of_lt T.obj₃ q n hnq
  have hz' : IsZero ((H.shift (n-1)).obj T.obj₃) :=
    F.isZero_rightDerivedFunctorPlus_homology_of_lt T.obj₃ q (n-1) (by omega)
  haveI : Epi ((H.shift n).map T.mor₁) :=
    (H.homologySequence_epi_shift_map_mor₁_iff T hT n).2 (hz.eq_of_tgt _ _)
  haveI : Mono ((H.shift n).map T.mor₁) :=
    (H.homologySequence_mono_shift_map_mor₁_iff T hT (n-1) n (by omega)).2
      (hz'.eq_of_src _ _)
  exact isIso_of_mono_of_epi ((H.shift n).map T.mor₁)

/-- The earned cutoff comparison retains exactly the original native
truncation inclusion under derived homology. -/
def nativeRightDerivedPostnikovTruncLTIso
    (X : DerivedCategory.Plus C) (q n : ℤ) (hnq : n < q) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).obj X)) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj X) := by
  letI := nativeRightDerivedPostnikovTruncLTMap_isIso F X q n hnq
  exact asIso (nativeRightDerivedPostnikovTruncLTMap F X q n)

/-- The comparison uses the original native inclusion as its hom. -/
@[simp]
theorem nativeRightDerivedPostnikovTruncLTIso_hom
    (X : DerivedCategory.Plus C) (q n : ℤ) (hnq : n < q) :
    (nativeRightDerivedPostnikovTruncLTIso F X q n hnq).hom =
      nativeRightDerivedPostnikovTruncLTMap F X q n := rfl

/-- Native truncation naturality is preserved by actual derived homology. -/
@[reassoc]
theorem nativeRightDerivedPostnikovTruncLTMap_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (q n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).map f)) ≫
        nativeRightDerivedPostnikovTruncLTMap F Y q n =
      nativeRightDerivedPostnikovTruncLTMap F X q n ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map f) := by
  exact (Functor.whiskerRight
    ((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι q)
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n)).naturality f

/-- Above the original total degree, upper-truncation comparison is a
natural isomorphism on all native bounded-below derived inputs. -/
def nativeRightDerivedPostnikovTruncLTNatIso (q n : ℤ) (hnq : n < q) :
    (DerivedCategory.Plus.TStructure.t (C := C)).truncLT q ⋙
        F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n :=
  NatIso.ofComponents (fun X => nativeRightDerivedPostnikovTruncLTIso F X q n hnq)
    (fun f => nativeRightDerivedPostnikovTruncLTMap_naturality F f q n)

/-- Below the original input bound, the actual upper-truncation image
has zero homology in every degree. -/
theorem nativeRightDerivedPostnikovTruncLT_isZero
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (q n : ℤ) (hqa : q ≤ a) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).obj X))) :=
  (DerivedCategory.Plus.homologyFunctor D n).map_isZero
    (F.rightDerivedFunctorPlus.map_isZero
      ((DerivedCategory.Plus.TStructure.t (C := C)).isZero_eTruncLT_obj_obj X a q
        (by simpa using hqa)))

end CategoryTheory.Functor
