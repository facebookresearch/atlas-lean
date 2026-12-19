/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# A finite subobject quotient from an actual mono and epi

For an actual mono i : B ⟶ A and an actual epi p : B ⟶ Z, the quotient of
the represented copy of B by the represented copy of kernel p is canonically Z.
The representative isomorphisms and both cokernel universal properties construct
the isomorphism. No quotient-comparison isomorphism is supplied as an input.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Abelian

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The represented kernel quotient is the actual codomain of the epimorphism.

Let i : B ⟶ A be monic and p : B ⟶ Z be epic in an abelian category C.
Let h be the actual subobject inclusion mk(kernel.ι p ≫ i) ≤ mk i, obtained
for example from the factor kernel.ι p. The constructed typed isomorphism is
cokernel(Subobject.ofLE (mk(kernel.ι p ≫ i)) (mk i) h) ≅ Z.

Hypotheses: actual Mono i, Epi p and the displayed subobject relation only.
Source: native underlyingIso/ofLE, cokernel.mapIso and epiIsCokernelOfKernel.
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


/-- The finite quotient isomorphism respects the original epimorphism.

For an actual mono i : B ⟶ A and epi p : B ⟶ Z in an abelian category C,
let l be the represented kernel inclusion specified by h. The constructed iso χ
satisfies cokernel.π l ≫ χ.hom = (Subobject.underlyingIso i).hom ≫ p
as a morphism from the represented copy of B to Z.

Hypotheses: the same actual mono, epi and native subobject relation as the constructor.
Source: native cokernel.mapIso projection and IsColimit.fac for the epi/kernel cofork.
-/
theorem monoEpiSubobjectQuotientIso_hom {A B Z : C}
    (i : B ⟶ A) [Mono i] (p : B ⟶ Z) [Epi p]
    (h : Subobject.mk (kernel.ι p ≫ i) ≤ Subobject.mk i) :
    cokernel.π (Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i) h) ≫
        (monoEpiSubobjectQuotientIso i p h).hom =
      (Subobject.underlyingIso i).hom ≫ p := by
  dsimp only [monoEpiSubobjectQuotientIso, Iso.trans_hom, cokernel.mapIso_hom]
  rw [← Category.assoc, cokernel.π_desc, Category.assoc]
  apply congrArg (fun t => (Subobject.underlyingIso i).hom ≫ t)
  change cokernel.π (kernel.ι p) ≫ (cokernelIsCokernel (kernel.ι p)).desc
    (CokernelCofork.ofπ p (kernel.condition p)) = p
  exact (cokernelIsCokernel (kernel.ι p)).fac
    (CokernelCofork.ofπ p (kernel.condition p)) WalkingParallelPair.one

end CategoryTheory.Abelian
