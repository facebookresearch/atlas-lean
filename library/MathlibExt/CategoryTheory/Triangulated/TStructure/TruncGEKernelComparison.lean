/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Filtration comparison for a truncation cut

A map from an object to a right term in degrees at least the cut factors through
the canonical truncation projection. This induces a morphism between the two
kernel subobjects on the same image of the middle object. If the cut is a
distinguished triangle whose left term lies below the cut, its actual homology
image is the canonical truncation kernel.
-/

@[expose] public section
noncomputable section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v v' u u'

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

variable (t : TStructure C) (H : C ⥤ D)

/-- The canonical projection kernel maps into the kernel of any actual
projection to a right term supported at or above the cut. -/
theorem kernelSubobject_map_truncGEπ_le (b : ℤ) {X Y : C} (g : X ⟶ Y) [t.IsGE Y b] :
    kernelSubobject (H.map ((t.truncGEπ b).app X)) ≤ kernelSubobject (H.map g) := by
  let p : X ⟶ (t.truncGE b).obj X := (t.truncGEπ b).app X
  let k : (t.truncGE b).obj X ⟶ Y := t.descTruncGE g b
  have hk : H.map p ≫ H.map k = H.map g :=
    (H.map_comp p k).symm.trans
      (congrArg (fun f : X ⟶ Y => H.map f) (t.π_descTruncGE g b))
  change kernelSubobject (H.map p) ≤ kernelSubobject (H.map g)
  rw [← hk]
  exact kernelSubobject_comp_le (H.map p) (H.map k)

/-- The induced map of kernel objects over the same middle object. -/
def truncGEKernelComparison (b : ℤ) {X Y : C} (g : X ⟶ Y) [t.IsGE Y b] :
    (kernelSubobject (H.map ((t.truncGEπ b).app X)) : D) ⟶ kernelSubobject (H.map g) :=
  Subobject.ofLE _ _ (t.kernelSubobject_map_truncGEπ_le H b g)

/-- The comparison commutes with the actual inclusions into the middle object. -/
@[reassoc]
theorem truncGEKernelComparison_arrow (b : ℤ) {X Y : C} (g : X ⟶ Y) [t.IsGE Y b] :
    t.truncGEKernelComparison H b g ≫ (kernelSubobject (H.map g)).arrow =
      (kernelSubobject (H.map ((t.truncGEπ b).app X))).arrow :=
  Subobject.ofLE_arrow (t.kernelSubobject_map_truncGEπ_le H b g)

/-- For an exact image-kernel pair after applying a functor, the two support
bounds identify its actual image with the canonical kernel on the same object. -/
theorem imageSubobject_map_eq_kernelSubobject_map_truncGEπ [H.PreservesZeroMorphisms]
    (b : ℤ) {U X Y : C} (f : U ⟶ X) (g : X ⟶ Y)
    [t.IsLE U (b - 1)] [t.IsGE Y b]
    (himage : imageSubobject (H.map f) = kernelSubobject (H.map g)) :
    imageSubobject (H.map f) = kernelSubobject (H.map ((t.truncGEπ b).app X)) := by
  let p : X ⟶ (t.truncGE b).obj X := (t.truncGEπ b).app X
  have hz : f ≫ p = 0 := t.zero (f ≫ p) (b - 1) b (sub_lt_self b zero_lt_one)
  have hcomp : H.map f ≫ H.map p = 0 :=
    (H.map_comp f p).symm.trans
      ((congrArg (fun k : U ⟶ (t.truncGE b).obj X => H.map k) hz).trans (H.map_zero _ _))
  change imageSubobject (H.map f) = kernelSubobject (H.map p)
  refine le_antisymm ?_ ?_
  · exact imageSubobject_le (H.map f)
      (factorThruKernelSubobject (H.map p) (H.map f) hcomp)
      (factorThruKernelSubobject_comp_arrow (H.map p) (H.map f) hcomp)
  · rw [himage]
    exact t.kernelSubobject_map_truncGEπ_le H b g

/-- The image of the actual left leg of a distinguished cutoff triangle is
the canonical truncation kernel on the image of its literal middle object. -/
theorem imageSubobject_map_mor₁_eq_kernelSubobject_map_truncGEπ [H.IsHomological]
    (T : Triangle C) (hT : T ∈ distTriang C) (b : ℤ)
    [t.IsLE T.obj₁ (b - 1)] [t.IsGE T.obj₃ b] :
    imageSubobject (H.map T.mor₁) = kernelSubobject (H.map ((t.truncGEπ b).app T.obj₂)) := by
  let S := (shortComplexOfDistTriangle T hT).map H
  have hS : S.Exact := H.map_distinguished_exact T hT
  have himage : imageSubobject (H.map T.mor₁) = kernelSubobject (H.map T.mor₂) :=
    (ShortComplex.exact_iff_image_eq_kernel S).mp hS
  exact t.imageSubobject_map_eq_kernelSubobject_map_truncGEπ H b T.mor₁ T.mor₂ himage

end CategoryTheory.Triangulated.TStructure
