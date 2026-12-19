/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberSharpCriteria
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# A kernel-Hom cokernel obstruction to lifting an endpoint-fiber point

Fix a row morphism `φ : S ⟶ T`, a source object `P`, and a source lift
`b` of `y`. The native kernel map induces an additive map
`Hom(P,kernel S.g) → Hom(P,kernel T.g)`. A target lift is hit by the
fiber map exactly when its difference from `φ_*(b)` belongs to the
range of this Hom map. Its class in the native additive quotient by
that range is the lifting obstruction.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} [HasKernel S.g] [HasKernel T.g]
  (φ : S ⟶ T) (P : C)

/-- The native kernel map acts additively on Hom from the fixed source.

\(K_{\phi,P}(k)=k\star\ker(\phi)\).

Source: derived here. -/
def kernelFiberHomMap : (P ⟶ kernel S.g) →+ (P ⟶ kernel T.g) where
  toFun k := k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  map_zero' := by simp only [zero_comp]
  map_add' k l := Preadditive.add_comp _ _ _ _ _ _

/-- A target lift lies in the fiber image exactly when its kernel difference lies in the Hom range.

\(\exists x,\ \phi_*(x)=z\Longleftrightarrow d_K(z,\phi_*(b))\in\operatorname{im}K_{\phi,P}\).

Source: derived here. -/
theorem kernelFiberRowMap_lift_iff_range {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : T.endpointFiber (y ≫ φ.τ₃)) :
    (∃ x : S.endpointFiber y, endpointFiberRowMap φ x = z) ↔
      kernelFiberDifference z (endpointFiberRowMap φ b) ∈ (kernelFiberHomMap φ P).range := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨kernelFiberDifference x b, ?_⟩
    exact (kernelFiberDifference_row φ x b).symm
  · rintro ⟨k, hk⟩
    refine ⟨kernelFiberTranslate k b, ?_⟩
    rw [kernelFiberTranslate_row]
    change kernelFiberTranslate ((kernelFiberHomMap φ P) k) (endpointFiberRowMap φ b) = z
    rw [hk]
    exact kernelFiberTranslate_difference z (endpointFiberRowMap φ b)

/-- The lifting obstruction is the target difference class modulo the kernel-Hom image.

\(o_b(z)=[d_K(z,\phi_*(b))]\in\operatorname{Hom}(P,\ker g_T)/\operatorname{im}K_{\phi,P}\).

Source: derived here. -/
def kernelFiberLiftObstruction {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : T.endpointFiber (y ≫ φ.τ₃)) :
    (P ⟶ kernel T.g) ⧸ (kernelFiberHomMap φ P).range :=
  QuotientAddGroup.mk (kernelFiberDifference z (endpointFiberRowMap φ b))

/-- Vanishing of the native quotient class is exactly existence of an endpoint-fiber lift.

\(o_b(z)=0\Longleftrightarrow\exists x,\ \phi_*(x)=z\).

Source: derived here. -/
theorem kernelFiberLiftObstruction_eq_zero_iff {y : P ⟶ S.X₃}
    (b : S.endpointFiber y) (z : T.endpointFiber (y ≫ φ.τ₃)) :
    kernelFiberLiftObstruction φ P b z = 0 ↔
      ∃ x : S.endpointFiber y, endpointFiberRowMap φ x = z := by
  rw [kernelFiberLiftObstruction, QuotientAddGroup.eq_zero_iff]
  exact (kernelFiberRowMap_lift_iff_range φ P b z).symm

end CategoryTheory.ShortComplex
