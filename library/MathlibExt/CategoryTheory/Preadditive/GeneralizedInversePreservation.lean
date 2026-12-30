/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive preservation at a differential with a generalized inverse

If `f ≫ g ≫ f = f`, the endomorphism `id - f ≫ g` retracts onto
the kernel of `f`, and `id - g ≫ f` sections its cokernel. An additive
functor retains these two identities. The mapped original kernel and
cokernel therefore retain their universal properties.

The result concerns the displayed morphism. It applies without an
exactness assumption on the functor or an existence assumption on other
kernels and cokernels in either category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Functor

open Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
  {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)

/-- An additive functor preserves the kernel of a morphism with a generalized inverse. -/
theorem preservesKernel_of_generalizedInverse (hfgf : f ≫ g ≫ f = f) :
    PreservesLimit (parallelPair f 0) F := by
  refine { preserves := ?_ }
  intro c hc
  let cK : KernelFork f := c
  have hcK : IsLimit cK := hc
  have hw : (𝟙 X - f ≫ g) ≫ f = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hfgf, sub_self]
  let r : X ⟶ cK.pt := hcK.lift (KernelFork.ofι (𝟙 X - f ≫ g) hw)
  have hr : r ≫ cK.ι = 𝟙 X - f ≫ g := hcK.fac _ WalkingParallelPair.zero
  have hιr : cK.ι ≫ r = 𝟙 cK.pt := by
    apply Fork.IsLimit.hom_ext hcK
    rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, cK.condition, Limits.zero_comp, sub_zero, Category.id_comp]
  have hmap : IsLimit (cK.map F) :=
    KernelFork.IsLimit.ofι (F.map cK.ι) (cK.map_condition F)
      (fun k _ => k ≫ F.map r)
      (by
        intro A k hk
        calc
          (k ≫ F.map r) ≫ F.map cK.ι = k ≫ F.map (r ≫ cK.ι) := by
            rw [F.map_comp, Category.assoc]
          _ = k ≫ F.map (𝟙 X - f ≫ g) := by rw [hr]
          _ = k := by
            rw [F.map_sub, F.map_id, F.map_comp, Preadditive.comp_sub,
              Category.comp_id, ← Category.assoc, hk, Limits.zero_comp, sub_zero])
      (by
        intro A k hk m hm
        calc
          m = m ≫ F.map (𝟙 cK.pt) := by rw [F.map_id, Category.comp_id]
          _ = m ≫ F.map (cK.ι ≫ r) := by rw [hιr]
          _ = (m ≫ F.map cK.ι) ≫ F.map r := by
            rw [F.map_comp, Category.assoc]
          _ = k ≫ F.map r := by rw [hm])
  exact ⟨(KernelFork.isLimitMapConeEquiv cK F).symm hmap⟩

/-- An additive functor preserves the cokernel of a morphism with a generalized inverse. -/
theorem preservesCokernel_of_generalizedInverse (hfgf : f ≫ g ≫ f = f) :
    PreservesColimit (parallelPair f 0) F := by
  refine { preserves := ?_ }
  intro c hc
  let cQ : CokernelCofork f := c
  have hcQ : IsColimit cQ := hc
  have hw : f ≫ (𝟙 Y - g ≫ f) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, hfgf, sub_self]
  let t : cQ.pt ⟶ Y := hcQ.desc (CokernelCofork.ofπ (𝟙 Y - g ≫ f) hw)
  have ht : cQ.π ≫ t = 𝟙 Y - g ≫ f := hcQ.fac _ WalkingParallelPair.one
  have htπ : t ≫ cQ.π = 𝟙 cQ.pt := by
    apply Cofork.IsColimit.hom_ext hcQ
    rw [← Category.assoc, ht, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, cQ.condition, Limits.comp_zero, sub_zero, Category.comp_id]
  have hmap : IsColimit (cQ.map F) :=
    CokernelCofork.IsColimit.ofπ (F.map cQ.π) (cQ.map_condition F)
      (fun k _ => F.map t ≫ k)
      (by
        intro A k hk
        calc
          F.map cQ.π ≫ (F.map t ≫ k) = F.map (cQ.π ≫ t) ≫ k := by
            rw [F.map_comp, Category.assoc]
          _ = F.map (𝟙 Y - g ≫ f) ≫ k := by rw [ht]
          _ = k := by
            rw [F.map_sub, F.map_id, F.map_comp, Preadditive.sub_comp,
              Category.id_comp, Category.assoc, hk, Limits.comp_zero, sub_zero])
      (by
        intro A k hk m hm
        calc
          m = F.map (𝟙 cQ.pt) ≫ m := by rw [F.map_id, Category.id_comp]
          _ = F.map (t ≫ cQ.π) ≫ m := by rw [htπ]
          _ = F.map t ≫ (F.map cQ.π ≫ m) := by
            rw [F.map_comp, Category.assoc]
          _ = F.map t ≫ k := by rw [hm])
  exact ⟨(CokernelCofork.isColimitMapCoconeEquiv cQ F).symm hmap⟩

end CategoryTheory.Functor
