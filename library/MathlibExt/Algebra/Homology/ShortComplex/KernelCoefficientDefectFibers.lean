/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectMonicity

/-!
# Intermediate primitives for coefficient endpoint fibers

Fix an original endpoint fiber of a short complex S, a base lift b, and an additive
functor F. A target lift z determines a difference in ker F(S.g). Its class modulo
postcomposition with the kernel comparison is the comparison obstruction.
When an intermediate primitive v : F(P) → F(ker S.g) represents that difference,
the remaining original lifting problem is its source-defect class. A monic
comparison makes this criterion independent of kernel ambiguity. The statements
retain the actual original and mapped endpoint-fiber maps.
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

/-- For b in the original fiber and z in its F-image fiber, this is
[d(z,F(b))] modulo Hom(F(P),F(ker S.g)) followed by κ. -/
def comparisonObstruction {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map F).endpointFiber (F.map y)) : comparisonDefect (S := S) P F :=
  QuotientAddGroup.mk (kernelFiberDifference z (endpointFiberMap F b))

/-- The comparison obstruction is the image of the existing coefficient lifting
obstruction under the quotient map which enlarges its range. -/
theorem comparisonObstruction_eq_map {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map F).endpointFiber (F.map y)) :
    comparisonObstruction (S := S) P F b z =
      comparisonDefectMap (S := S) P F
        (kernelFiberCoefficientObstruction (S := S) P F b z) := by
  rfl

/-- The comparison obstruction of z is zero exactly when its difference from
F(b) has an intermediate kernel primitive v : F(P) → F(ker S.g). -/
theorem comparisonObstruction_eq_zero_iff {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map F).endpointFiber (F.map y)) :
    comparisonObstruction (S := S) P F b z = 0 ↔
      ∃ v : F.obj P ⟶ F.obj (kernel S.g),
        v ≫ kernelComparison S.g F = kernelFiberDifference z (endpointFiberMap F b) := by
  rw [comparisonObstruction, QuotientAddGroup.eq_zero_iff]
  rfl

/-- Changing the original base lift does not change the comparison obstruction.
The difference of the two bases is already a compared original kernel morphism. -/
theorem comparisonObstruction_base_independent {y : P ⟶ S.X₃}
    (b c : S.endpointFiber y) (z : (S.map F).endpointFiber (F.map y)) :
    comparisonObstruction (S := S) P F b z =
      comparisonObstruction (S := S) P F c z := by
  rw [comparisonObstruction_eq_map, comparisonObstruction_eq_map]
  exact congrArg (comparisonDefectMap (S := S) P F)
    (kernelFiberCoefficientObstruction_base_independent (S := S) P F b c z)

/-- Every comparison-defect class occurs as the obstruction of an actual target
fiber element obtained by translating F(b) by a target kernel morphism. -/
theorem comparisonObstruction_surjective {y : P ⟶ S.X₃} (b : S.endpointFiber y) :
    Function.Surjective (comparisonObstruction (S := S) P F b) := by
  intro q
  refine QuotientAddGroup.induction_on q ?_
  intro k
  refine ⟨kernelFiberTranslate k (endpointFiberMap F b), ?_⟩
  change QuotientAddGroup.mk
    (kernelFiberDifference (kernelFiberTranslate k (endpointFiberMap F b))
      (endpointFiberMap F b)) = QuotientAddGroup.mk k
  rw [kernelFiberDifference_translate]

/-- A nonzero comparison obstruction rules out an original coefficient preimage
of the target lift z. -/
theorem no_original_lift_of_comparisonObstruction_ne_zero {y : P ⟶ S.X₃}
    (b : S.endpointFiber y) (z : (S.map F).endpointFiber (F.map y))
    (hz : comparisonObstruction (S := S) P F b z ≠ 0) :
    ¬ ∃ x : S.endpointFiber y, endpointFiberMap F x = z := by
  intro h
  have hc := (kernelFiberCoefficientObstruction_eq_zero_iff (S := S) P F b z).2 h
  apply hz
  rw [comparisonObstruction_eq_map, hc, map_zero]

/-- If v is an intermediate primitive for the target difference, its source
class maps to exactly the original coefficient lifting obstruction. -/
theorem sourceDefectMap_primitive {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map F).endpointFiber (F.map y))
    (v : F.obj P ⟶ F.obj (kernel S.g))
    (hv : kernelFiberDifference z (endpointFiberMap F b) = v ≫ kernelComparison S.g F) :
    sourceDefectMap (S := S) P F (QuotientAddGroup.mk v) =
      kernelFiberCoefficientObstruction (S := S) P F b z := by
  rw [sourceDefectMap_mk, kernelFiberCoefficientObstruction, hv]

/-- For an intermediate primitive v, an original preimage exists exactly when
v differs from F(k) by a morphism killed by κ, for some original k : P → ker S.g. -/
theorem original_lift_iff_primitive_ambiguity {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map F).endpointFiber (F.map y))
    (v : F.obj P ⟶ F.obj (kernel S.g))
    (hv : kernelFiberDifference z (endpointFiberMap F b) = v ≫ kernelComparison S.g F) :
    (∃ x : S.endpointFiber y, endpointFiberMap F x = z) ↔
      ∃ k : P ⟶ kernel S.g, (v - F.map k) ≫ kernelComparison S.g F = 0 := by
  rw [← kernelFiberCoefficientObstruction_eq_zero_iff (S := S) P F b z,
    ← sourceDefectMap_primitive (S := S) P F b z v hv, sourceDefectMap_mk_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [Preadditive.sub_comp, hk, sub_self]⟩
  · rintro ⟨k, hk⟩
    rw [Preadditive.sub_comp, sub_eq_zero] at hk
    exact ⟨k, hk.symm⟩

/-- For monic κ and an intermediate primitive v, the original lifting criterion
is precisely v ∈ im(Hom(P,ker S.g) → Hom(F(P),F(ker S.g))). -/
theorem original_lift_iff_source_image [Mono (kernelComparison S.g F)]
    {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map F).endpointFiber (F.map y))
    (v : F.obj P ⟶ F.obj (kernel S.g))
    (hv : kernelFiberDifference z (endpointFiberMap F b) = v ≫ kernelComparison S.g F) :
    (∃ x : S.endpointFiber y, endpointFiberMap F x = z) ↔ v ∈ sourceImage (S := S) P F := by
  rw [← kernelFiberCoefficientObstruction_eq_zero_iff (S := S) P F b z,
    ← sourceDefectMap_primitive (S := S) P F b z v hv,
    sourceDefectMap_mk_eq_zero_iff_original]
  rfl

end CategoryTheory.ShortComplex.KernelCoefficientDefects
