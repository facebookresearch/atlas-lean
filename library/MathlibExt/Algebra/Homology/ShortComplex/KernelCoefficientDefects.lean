/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberCoefficientObstruction
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Source fullness and kernel comparison in coefficient lifting

Let F : C ⥤ D be additive between preadditive categories, let S be a short complex,
and fix P in C. Assume that S.g and F(S.g) have kernels. Put
B = Hom(F(P), F(ker S.g)), E = Hom(F(P), ker F(S.g)), and let κ be the kernel comparison.
The coefficient action Hom(P, ker S.g) → E factors through B: first map a morphism
by F, then compose with κ. The source quotient B/im F records failure to obtain
an intermediate morphism from the original category. The quotient E/im(- ⋆ κ)
records failure of the kernel comparison. Their intervening quotient is the
existing coefficient endpoint-fiber obstruction group.

The constructions use the native additive Hom maps and quotient maps. Category,
object and morphism universes of C and D are independent. The three quotients
lie in the morphism universe of D.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F : C ⥤ D) [F.Additive] [HasKernel (F.map S.g)]

/-- For additive F and a kernel of S.g, this is the image of
Hom(P, ker S.g) → Hom(F(P), F(ker S.g)). -/
def sourceImage : AddSubgroup (F.obj P ⟶ F.obj (kernel S.g)) :=
  (F.mapAddHom : (P ⟶ kernel S.g) →+ (F.obj P ⟶ F.obj (kernel S.g))).range

/-- For the same F,S,P, the source defect is
Hom(F(P), F(ker S.g)) modulo the image of the original kernel Hom group. -/
abbrev sourceDefect : Type vD :=
  (F.obj P ⟶ F.obj (kernel S.g)) ⧸ sourceImage (S := S) P F

/-- For the same F,S,P and κ : F(ker S.g) → ker F(S.g), the comparison defect is
Hom(F(P), ker F(S.g)) modulo the range of postcomposition with κ. -/
abbrev comparisonDefect : Type vD :=
  (F.obj P ⟶ kernel (F.map S.g)) ⧸
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range

/-- The existing coefficient action factors through the native map on Hom groups:
K(k) = F(k) ⋆ κ for k : P → ker S.g. -/
theorem coefficientHom_factor :
    kernelFiberCoefficientHomMap (S := S) P F =
      (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).comp F.mapAddHom := by
  rfl

/-- The range of the original coefficient action lies in the range of
postcomposition with κ, since F(k) is an intermediate morphism. -/
theorem coefficient_range_le_comparison_range :
    (kernelFiberCoefficientHomMap (S := S) P F).range ≤
      (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range := by
  rintro z ⟨k, rfl⟩
  exact ⟨F.map k, rfl⟩

/-- Postcomposition with κ induces the source-defect map
[B] → [B ⋆ κ] in the existing coefficient obstruction quotient. -/
def sourceDefectMap : sourceDefect (S := S) P F →+
    (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range :=
  QuotientAddGroup.map (sourceImage (S := S) P F)
    (kernelFiberCoefficientHomMap (S := S) P F).range
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)) (by
      rintro z ⟨k, rfl⟩
      exact ⟨k, rfl⟩)

/-- Enlarging the coefficient range to the comparison range gives the map
[k] → [k] from coefficient obstructions to comparison defects. -/
def comparisonDefectMap :
    ((F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) →+
      comparisonDefect (S := S) P F :=
  QuotientAddGroup.map (kernelFiberCoefficientHomMap (S := S) P F).range
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range
    (AddMonoidHom.id _) (by
      rintro z ⟨k, rfl⟩
      exact ⟨F.map k, rfl⟩)

/-- The source-defect map sends the class of b : F(P) → F(ker S.g) to [b ⋆ κ]. -/
@[simp]
theorem sourceDefectMap_mk (b : F.obj P ⟶ F.obj (kernel S.g)) :
    sourceDefectMap (S := S) P F (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (b ≫ kernelComparison S.g F) := by
  rfl

/-- The comparison-defect map retains the representative k : F(P) → ker F(S.g). -/
@[simp]
theorem comparisonDefectMap_mk (k : F.obj P ⟶ kernel (F.map S.g)) :
    comparisonDefectMap (S := S) P F (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk k := by
  rfl

/-- Every source-defect class maps to zero in the comparison quotient:
[b ⋆ κ] is already a comparison image. -/
@[simp]
theorem comparisonDefectMap_sourceDefectMap (x : sourceDefect (S := S) P F) :
    comparisonDefectMap (S := S) P F (sourceDefectMap (S := S) P F x) = 0 := by
  refine QuotientAddGroup.induction_on x ?_
  intro b
  rw [sourceDefectMap_mk, comparisonDefectMap_mk, QuotientAddGroup.eq_zero_iff]
  exact ⟨b, rfl⟩

end CategoryTheory.ShortComplex.KernelCoefficientDefects
