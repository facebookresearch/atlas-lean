/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberObstruction

/-!
# Every obstruction class is represented by a target lift

Fix a source lift `b` and a row morphism `φ : S ⟶ T`. Translating the
target base `φ_*(b)` by any target kernel-Hom map gives a target lift
whose obstruction is that map's quotient class. Hence the obstruction
map from the target fiber is surjective. Every obstruction vanishes
exactly when every target lift has a source preimage.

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

/-- Translating the target base realizes any kernel-Hom quotient representative.

\(o_b(T_k(\phi_*(b)))=[k]\).

Source: derived here. -/
theorem kernelFiberLiftObstruction_target_translation (b : S.endpointFiber y)
    (k : P ⟶ kernel T.g) :
    kernelFiberLiftObstruction φ P b (kernelFiberTranslate k (endpointFiberRowMap φ b)) =
      (QuotientAddGroup.mk k : (P ⟶ kernel T.g) ⧸ (kernelFiberHomMap φ P).range) := by
  rw [kernelFiberLiftObstruction, kernelFiberDifference_translate]

/-- Every kernel-Hom cokernel class is the obstruction of a target fiber point.

\(o_b:\operatorname{Fiber}_T(P,y\star\phi_3)\to\operatorname{coker}K_{\phi,P}
\text{ is surjective}\).

Source: derived here. -/
theorem kernelFiberLiftObstruction_surjective (b : S.endpointFiber y) :
    Function.Surjective (kernelFiberLiftObstruction φ P b) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro k
  exact ⟨kernelFiberTranslate k (endpointFiberRowMap φ b),
    kernelFiberLiftObstruction_target_translation φ P b k⟩

/-- Every target lift is hit exactly when every target obstruction vanishes.

\(\phi_*\text{ surjective}\Longleftrightarrow\forall z,\ o_b(z)=0\).

Source: derived here. -/
theorem kernelFiberRowMap_surjective_iff_obstructions_zero (b : S.endpointFiber y) :
    Function.Surjective (endpointFiberRowMap φ (y := y)) ↔
      ∀ z : T.endpointFiber (y ≫ φ.τ₃), kernelFiberLiftObstruction φ P b z = 0 := by
  constructor
  · intro h z
    exact (kernelFiberLiftObstruction_eq_zero_iff φ P b z).mpr (h z)
  · intro h z
    exact (kernelFiberLiftObstruction_eq_zero_iff φ P b z).mp (h z)

end CategoryTheory.ShortComplex
