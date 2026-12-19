/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# A subobject quotient from a monomorphism and epimorphism

Let i : B ⟶ A be a monomorphism and p : B ⟶ Z an epimorphism in an
abelian category. The quotient of the subobject represented by i by the
subobject represented by kernel.ι p ≫ i is isomorphic to Z. The
isomorphism respects the projection induced by p.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Abelian

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let C be abelian, let i : B ⟶ A be monic and p : B ⟶ Z be epic,
and let h : Subobject.mk (kernel.ι p ≫ i) ≤ Subobject.mk i.
For l = Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i) h,
this is an isomorphism cokernel l ≅ Z.
-/
def monoEpiSubobjectQuotientIso {A B Z : C} (i : B ⟶ A) [Mono i] (p : B ⟶ Z) [Epi p]
    (h : Subobject.mk (kernel.ι p ≫ i) ≤ Subobject.mk i) :
    cokernel (Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i) h) ≅ Z := by
  let κ := kernel.ι p
  let l := Subobject.ofLE (Subobject.mk (κ ≫ i)) (Subobject.mk i) h
  let a := Subobject.underlyingIso (κ ≫ i)
  let b := Subobject.underlyingIso i
  have hl : l = a.hom ≫ κ ≫ b.inv :=
    Subobject.ofLE_mk_le_mk_of_comm κ (by rfl)
  have hlh : l ≫ b.hom = a.hom ≫ κ := by
    calc
      l ≫ b.hom = (a.hom ≫ κ ≫ b.inv) ≫ b.hom := congrArg (fun t => t ≫ b.hom) hl
      _ = a.hom ≫ ((κ ≫ b.inv) ≫ b.hom) := Category.assoc _ _ _
      _ = a.hom ≫ (κ ≫ (b.inv ≫ b.hom)) :=
        congrArg (fun t => a.hom ≫ t) (Category.assoc κ b.inv b.hom)
      _ = a.hom ≫ κ := by rw [Iso.inv_hom_id, Category.comp_id]
  let e : cokernel l ≅ cokernel κ := cokernel.mapIso (f := l) κ a b hlh
  let s : KernelFork p := KernelFork.ofι κ (kernel.condition p)
  let hs : IsLimit s := kernelIsKernel p
  let ht := Abelian.epiIsCokernelOfKernel s hs
  let w : cokernel κ ≅ Z := (cokernelIsCokernel κ).coconePointUniqueUpToIso ht
  exact e ≪≫ w


set_option backward.isDefEq.respectTransparency.types false in
/-- Let i : B ⟶ A be monic and p : B ⟶ Z be epic in an abelian C.
Let h : Subobject.mk (kernel.ι p ≫ i) ≤ Subobject.mk i and put
l = Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i) h.
The isomorphism χ : cokernel l ≅ Z satisfies
cokernel.π l ≫ χ.hom = (Subobject.underlyingIso i).hom ≫ p.
-/
theorem monoEpiSubobjectQuotientIso_hom {A B Z : C}
    (i : B ⟶ A) [Mono i] (p : B ⟶ Z) [Epi p]
    (h : Subobject.mk (kernel.ι p ≫ i) ≤ Subobject.mk i) :
    cokernel.π (Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i) h) ≫
        (monoEpiSubobjectQuotientIso i p h).hom =
      (Subobject.underlyingIso i).hom ≫ p := by
  dsimp only [monoEpiSubobjectQuotientIso, Iso.trans_hom, cokernel.mapIso_hom]
  erw [← Category.assoc, cokernel.π_desc, Category.assoc]
  apply congrArg (fun t => (Subobject.underlyingIso i).hom ≫ t)
  change cokernel.π (kernel.ι p) ≫ (cokernelIsCokernel (kernel.ι p)).desc
    (CokernelCofork.ofπ p (kernel.condition p)) = p
  exact (cokernelIsCokernel (kernel.ι p)).fac
    (CokernelCofork.ofπ p (kernel.condition p)) WalkingParallelPair.one

end CategoryTheory.Abelian
