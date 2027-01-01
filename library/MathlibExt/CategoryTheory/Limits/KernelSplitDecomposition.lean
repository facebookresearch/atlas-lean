/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# A kernel from an explicit split decomposition

If e identifies a summand killed by f and the two actual summand pieces
sum to the identity, native kernel.lift identifies that summand with the
chosen kernel. No kernel isomorphism is assumed in the input.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Limits

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

noncomputable def kernelIsoOfSplitDecomposition {A B S : C}
    (f : B ⟶ A) (e : S ⟶ B) (t : B ⟶ S) (r : A ⟶ B)
    (hef : e ≫ f = 0) (het : e ≫ t = 𝟙 S)
    (hdecomp : f ≫ r + t ≫ e = 𝟙 B) : kernel f ≅ S where
  hom := kernel.ι f ≫ t
  inv := kernel.lift f e hef
  hom_inv_id := by
    have hk : kernel.ι f ≫ t ≫ e = kernel.ι f := by
      calc
        kernel.ι f ≫ t ≫ e = kernel.ι f ≫ (f ≫ r + t ≫ e) := by
          simp only [Preadditive.comp_add, ← Category.assoc, kernel.condition,
            Limits.zero_comp, zero_add]
        _ = kernel.ι f := by rw [hdecomp, Category.comp_id]
    apply (cancel_mono (kernel.ι f)).1
    change ((kernel.ι f ≫ t) ≫ kernel.lift f e hef) ≫ kernel.ι f =
      𝟙 (kernel f) ≫ kernel.ι f
    calc
      ((kernel.ι f ≫ t) ≫ kernel.lift f e hef) ≫ kernel.ι f =
          kernel.ι f ≫ t ≫ e := by simp only [Category.assoc, kernel.lift_ι]
      _ = kernel.ι f := hk
      _ = 𝟙 (kernel f) ≫ kernel.ι f := by rw [Category.id_comp]
  inv_hom_id := by rw [← Category.assoc, kernel.lift_ι, het]

lemma kernelIsoOfSplitDecomposition_inv_ι {A B S : C}
    (f : B ⟶ A) (e : S ⟶ B) (t : B ⟶ S) (r : A ⟶ B)
    (hef : e ≫ f = 0) (het : e ≫ t = 𝟙 S)
    (hdecomp : f ≫ r + t ≫ e = 𝟙 B) :
    (kernelIsoOfSplitDecomposition f e t r hef het hdecomp).inv ≫ kernel.ι f = e :=
  kernel.lift_ι f e hef

end CategoryTheory.Limits
