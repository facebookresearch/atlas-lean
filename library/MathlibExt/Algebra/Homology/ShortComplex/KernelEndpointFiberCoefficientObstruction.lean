/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberSharpCoefficients
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# A coefficient lifting obstruction in the kernel-Hom cokernel

Let `H` be additive and choose a lift `b` in an endpoint fiber of `S`.
The compared kernel-Hom action maps `k` to `H.map k` followed by the
native kernel comparison. A target lift lies in the coefficient image
exactly when its difference from `H_*(b)` belongs to this action's
range. The class of that difference in the additive quotient by the
range is the coefficient lifting obstruction.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (H : C ⥤ D) [H.Additive] [HasKernel (H.map S.g)]

/-- The compared coefficient action is an additive map on kernel Hom groups.

\(K_{H,P}(k)=H(k)\star\kappa_H\).

Source: derived here. -/
def kernelFiberCoefficientHomMap : (P ⟶ kernel S.g) →+ (H.obj P ⟶ kernel (H.map S.g)) where
  toFun k := H.map k ≫ kernelComparison S.g H
  map_zero' := by simp only [H.map_zero, zero_comp]
  map_add' k l := by
    rw [H.map_add, Preadditive.add_comp]

/-- A target lift has an original coefficient preimage exactly when its difference lies in the
compared kernel-Hom range.

\(\exists x,\ H_*(x)=z\Longleftrightarrow d_K(z,H_*(b))\in\operatorname{im}K_{H,P}\).

Source: derived here. -/
theorem kernelFiberCoefficient_lift_iff_range {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map H).endpointFiber (H.map y)) :
    (∃ x : S.endpointFiber y, endpointFiberMap H x = z) ↔
      kernelFiberDifference z (endpointFiberMap H b) ∈
        (kernelFiberCoefficientHomMap P H).range := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨kernelFiberDifference x b, ?_⟩
    exact kernelFiberDifference_map_comparison H x b
  · rintro ⟨k, hk⟩
    refine ⟨kernelFiberTranslate k b, ?_⟩
    rw [kernelFiberTranslate_map_comparison]
    change kernelFiberTranslate ((kernelFiberCoefficientHomMap P H) k) (endpointFiberMap H b) = z
    rw [hk]
    exact kernelFiberTranslate_difference z (endpointFiberMap H b)

/-- The coefficient lifting obstruction is the target difference class modulo the compared range.

\(o^H_b(z)=[d_K(z,H_*(b))]\in\operatorname{Hom}(H(P),\ker H(g))/\operatorname{im}K_{H,P}\).

Source: derived here. -/
def kernelFiberCoefficientObstruction {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : (S.map H).endpointFiber (H.map y)) :
    (H.obj P ⟶ kernel (H.map S.g)) ⧸ (kernelFiberCoefficientHomMap P H).range :=
  QuotientAddGroup.mk (kernelFiberDifference z (endpointFiberMap H b))

/-- Vanishing of the coefficient obstruction is equivalent to an original fiber preimage.

\(o^H_b(z)=0\Longleftrightarrow\exists x,\ H_*(x)=z\).

Source: derived here. -/
theorem kernelFiberCoefficientObstruction_eq_zero_iff {y : P ⟶ S.X₃}
    (b : S.endpointFiber y) (z : (S.map H).endpointFiber (H.map y)) :
    kernelFiberCoefficientObstruction P H b z = 0 ↔
      ∃ x : S.endpointFiber y, endpointFiberMap H x = z := by
  rw [kernelFiberCoefficientObstruction, QuotientAddGroup.eq_zero_iff]
  exact (kernelFiberCoefficient_lift_iff_range P H b z).symm

/-- The coefficient obstruction is independent of the chosen original lift.

\(o^H_b(z)=o^H_c(z)\).

Source: derived here. -/
theorem kernelFiberCoefficientObstruction_base_independent {y : P ⟶ S.X₃}
    (b c : S.endpointFiber y) (z : (S.map H).endpointFiber (H.map y)) :
    kernelFiberCoefficientObstruction P H b z = kernelFiberCoefficientObstruction P H c z := by
  rw [kernelFiberCoefficientObstruction, kernelFiberCoefficientObstruction,
    QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨kernelFiberDifference c b, ?_⟩
  have h := kernelFiberDifference_cocycle z (endpointFiberMap H c) (endpointFiberMap H b)
  rw [← kernelFiberDifference_map_comparison] at h
  change H.map (kernelFiberDifference c b) ≫ kernelComparison S.g H = _
  rw [h]
  abel

end CategoryTheory.ShortComplex
