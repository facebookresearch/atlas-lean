/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarCokernelDiagramTransformations
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Endomorphism-ring actions on scalar cokernel diagrams

Native right whiskering by the additive scalar-row functor transports the full
endomorphism ring of an original object diagram to its scalar cokernel-row
diagram. The coefficient action is simultaneous at all indexing objects, respects
its noncommutative order, and retains the original projection characteristic.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type uJ} [Category.{vJ} J] (F : J ⥤ C) (n : ℤ)

/-- The endomorphism ring of an original diagram acts on all scalar cokernel rows at once. -/
def scalarCokernelDiagramEndRingHom : End F →+* End (F ⋙ scalarCokernelFunctor (C := C) n) where
  toFun r := End.of (whiskerRight r.asHom (scalarCokernelFunctor (C := C) n))
  map_one' := by
    apply End.ext
    change whiskerRight (𝟙 F) (scalarCokernelFunctor (C := C) n) = 𝟙 _
    apply NatTrans.ext
    funext j
    exact (scalarCokernelFunctor (C := C) n).map_id (F.obj j)
  map_mul' r s := by
    apply End.ext
    change whiskerRight (s.asHom ≫ r.asHom) (scalarCokernelFunctor (C := C) n) =
      whiskerRight s.asHom (scalarCokernelFunctor (C := C) n) ≫
        whiskerRight r.asHom (scalarCokernelFunctor (C := C) n)
    apply NatTrans.ext
    funext j
    exact (scalarCokernelFunctor (C := C) n).map_comp (s.asHom.app j) (r.asHom.app j)
  map_zero' := by
    apply End.ext
    change whiskerRight (0 : F ⟶ F) (scalarCokernelFunctor (C := C) n) = 0
    apply NatTrans.ext
    funext j
    exact (scalarCokernelFunctor (C := C) n).map_zero (F.obj j) (F.obj j)
  map_add' r s := by
    apply End.ext
    change whiskerRight (r.asHom + s.asHom) (scalarCokernelFunctor (C := C) n) =
      whiskerRight r.asHom (scalarCokernelFunctor (C := C) n) +
        whiskerRight s.asHom (scalarCokernelFunctor (C := C) n)
    apply NatTrans.ext
    funext j
    exact (scalarCokernelFunctor (C := C) n).map_add

/-- The first component of the entire diagram action is the original operator at that object. -/
theorem scalarCokernelDiagramEndRingHom_first (r : End F) (j : J) :
    (((scalarCokernelDiagramEndRingHom F n r).asHom).app j).τ₁ = r.asHom.app j := rfl

/-- The middle component of the entire diagram action is the original operator at that object. -/
theorem scalarCokernelDiagramEndRingHom_middle (r : End F) (j : J) :
    (((scalarCokernelDiagramEndRingHom F n r).asHom).app j).τ₂ = r.asHom.app j := rfl

/-- The quotient component retains its original diagram coefficient projection square. -/
@[reassoc] theorem scalarCokernelDiagramEndRingHom_quotient (r : End F) (j : J) :
    cokernel.π (n • 𝟙 (F.obj j)) ≫
        (((scalarCokernelDiagramEndRingHom F n r).asHom).app j).τ₃ =
      r.asHom.app j ≫ cokernel.π (n • 𝟙 (F.obj j)) := by
  simp only [scalarCokernelDiagramEndRingHom, scalarCokernelFunctor,
    scalarCokernelRowFunctor, scalarCokernelDiagramMap, cokernel.map, cokernel.π_desc]

/-- The simultaneous coefficient operators are natural along every original indexing arrow. -/
theorem scalarCokernelDiagramEndRingHom_naturality (r : End F) {j k : J} (a : j ⟶ k) :
    (F ⋙ scalarCokernelFunctor (C := C) n).map a ≫
        ((scalarCokernelDiagramEndRingHom F n r).asHom).app k =
      ((scalarCokernelDiagramEndRingHom F n r).asHom).app j ≫
        (F ⋙ scalarCokernelFunctor (C := C) n).map a :=
  ((scalarCokernelDiagramEndRingHom F n r).asHom).naturality a

/-- The third components give a natural coefficient action on the original quotient transition. -/
@[reassoc] theorem scalarCokernelDiagramEndRingHom_quotient_naturality
    (r : End F) {j k : J} (a : j ⟶ k) :
    (scalarCokernelDiagramMap F n a).τ₃ ≫
        (((scalarCokernelDiagramEndRingHom F n r).asHom).app k).τ₃ =
      (((scalarCokernelDiagramEndRingHom F n r).asHom).app j).τ₃ ≫
        (scalarCokernelDiagramMap F n a).τ₃ := by
  exact congrArg ShortComplex.Hom.τ₃
    (scalarCokernelDiagramEndRingHom_naturality F n r a)

end CategoryTheory.ShortComplex
