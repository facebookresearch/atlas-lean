/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# A splitting from an actual kernel fork and right section

For a short complex whose first map is the chosen kernel of its second map,
a right section of the second map lifts the complementary identity through
the native kernel fork. The resulting section and retraction are an actual
native short-complex splitting, without an injectivity or projectivity premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An actual limiting kernel fork and right section earn the native short-complex splitting. -/
def splittingOfKernelSection (S : ShortComplex C)
    (hf : IsLimit (KernelFork.ofι S.f S.zero)) (s : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 _) : S.Splitting := by
  let k : S.X₂ ⟶ S.X₂ := 𝟙 _ - S.g ≫ s
  have hk : k ≫ S.g = 0 := by
    change (𝟙 _ - S.g ≫ s) ≫ S.g = 0
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs,
      Category.comp_id, sub_self]
  let r := (KernelFork.IsLimit.lift' hf k hk).1
  have hr : r ≫ S.f = k := (KernelFork.IsLimit.lift' hf k hk).2
  refine { r := r, s := s, f_r := ?_, s_g := hs, id := ?_ }
  · apply Fork.IsLimit.hom_ext hf
    change (S.f ≫ r) ≫ S.f = (𝟙 _) ≫ S.f
    rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, S.zero, zero_comp, sub_zero, Category.id_comp]
  · rw [hr]
    exact sub_add_cancel _ _

end CategoryTheory.ShortComplex
