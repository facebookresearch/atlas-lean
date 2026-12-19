/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberObstruction

/-!
# Base independence and kernel translations of the fiber lifting obstruction

The obstruction class of a target lift is independent of which source
lift is chosen as a base. Replacing the base changes its representative
by the image of the kernel difference of the two bases. Translating the
target lift adds the class of the translating kernel map. In particular,
translation by the image of a source kernel map does not change the
obstruction.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} [HasKernel S.g] [HasKernel T.g]
  (φ : S ⟶ T) (P : C) {y : P ⟶ S.X₃}

/-- The difference of obstruction representatives for two bases is the image of their difference.

\(d_K(z,\phi_*(b))-d_K(z,\phi_*(c))=K_{\phi,P}(d_K(c,b))\).

Source: derived here. -/
theorem kernelFiberObstructionRepresentative_change_base (b c : S.endpointFiber y)
    (z : T.endpointFiber (y ≫ φ.τ₃)) :
    kernelFiberDifference z (endpointFiberRowMap φ b) -
        kernelFiberDifference z (endpointFiberRowMap φ c) =
      (kernelFiberHomMap φ P) (kernelFiberDifference c b) := by
  have h := kernelFiberDifference_cocycle z (endpointFiberRowMap φ c) (endpointFiberRowMap φ b)
  rw [kernelFiberDifference_row] at h
  change _ = kernelFiberDifference c b ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  rw [h]
  abel

/-- The native quotient obstruction is independent of the chosen source lift.

\(o_b(z)=o_c(z)\).

Source: derived here. -/
theorem kernelFiberLiftObstruction_base_independent (b c : S.endpointFiber y)
    (z : T.endpointFiber (y ≫ φ.τ₃)) :
    kernelFiberLiftObstruction φ P b z = kernelFiberLiftObstruction φ P c z := by
  rw [kernelFiberLiftObstruction, kernelFiberLiftObstruction, QuotientAddGroup.eq_iff_sub_mem]
  rw [kernelFiberObstructionRepresentative_change_base]
  exact ⟨kernelFiberDifference c b, rfl⟩

/-- Translating the target lift adds the translating kernel class to the obstruction.

\(o_b(T_k(z))=[k]+o_b(z)\).

Source: derived here. -/
theorem kernelFiberLiftObstruction_translate (b : S.endpointFiber y)
    (z : T.endpointFiber (y ≫ φ.τ₃)) (k : P ⟶ kernel T.g) :
    kernelFiberLiftObstruction φ P b (kernelFiberTranslate k z) =
      (QuotientAddGroup.mk k : (P ⟶ kernel T.g) ⧸ (kernelFiberHomMap φ P).range) +
        kernelFiberLiftObstruction φ P b z := by
  rw [kernelFiberLiftObstruction, kernelFiberDifference_translate_left]
  exact QuotientAddGroup.mk_add _ _

/-- Translating by an image of the source kernel-Hom map leaves the obstruction unchanged.

\(o_b(T_{K_{\phi,P}(k)}(z))=o_b(z)\).

Source: derived here. -/
theorem kernelFiberLiftObstruction_translate_image (b : S.endpointFiber y)
    (z : T.endpointFiber (y ≫ φ.τ₃)) (k : P ⟶ kernel S.g) :
    kernelFiberLiftObstruction φ P b (kernelFiberTranslate ((kernelFiberHomMap φ P) k) z) =
      kernelFiberLiftObstruction φ P b z := by
  rw [kernelFiberLiftObstruction_translate]
  have hk : (QuotientAddGroup.mk ((kernelFiberHomMap φ P) k) :
      (P ⟶ kernel T.g) ⧸ (kernelFiberHomMap φ P).range) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨k, rfl⟩
  rw [hk, zero_add]

end CategoryTheory.ShortComplex
