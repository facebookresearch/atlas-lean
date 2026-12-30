/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.Cotangent

/-!
# Native extension of the cotangent linearization to a changed target

For an actual algebra map `g : A → B`, extension of scalars on the actual
linearization over `A` is naturally isomorphic to linearization over `B` after
composing the augmentation with `g`. The components are the inverses of the
native extension-of-scalars compositor `ModuleCat.extendScalarsComp`.

Reference: Stacks Project 92.3.3 and 92.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

universe u v

namespace CommAlgCat

variable (k : Type u) [CommRing k]
  {A B : CommAlgCat.{max u v} k}

/-- Scalar extension of the whole linearization functor is the actual
linearization after target composition. Its components are the inverses of
`ModuleCat.extendScalarsComp` on the Kähler differentials. -/
def cotangentTargetBaseChangeIso (g : A ⟶ B) :
    cotangentFunctor.{u, v} k A ⋙ ModuleCat.extendScalars g.hom.toRingHom ≅
      Over.map g ⋙ cotangentFunctor.{u, v} k B := by
  let c (P : Over A) : (ModuleCat.extendScalars g.hom.toRingHom).obj (cotangent.{u, v} k A P) ≅
      cotangent.{u, v} k B ((Over.map g).obj P) := by
    let ΩP : ModuleCat.{max u v} P.left := ModuleCat.of P.left (KaehlerDifferential k P.left)
    let e := (ModuleCat.extendScalarsComp P.hom.hom.toRingHom g.hom.toRingHom).app ΩP
    dsimp only [cotangent, cotangentAlgebra, Over.map, Functor.comp_obj,
      ModuleCat.extendScalars, ModuleCat.ExtendScalars.obj']
    exact e.symm
  have unit (P : Over A) (p : P.left) :
      (c P).hom.hom ((1 : B) ⊗ₜ[A,g.hom.toRingHom] (cotangentTensor.{u, v} k A P 1 p)) =
        cotangentTensor.{u, v} k B ((Over.map g).obj P) 1 p := by
    letI : Algebra P.left A := cotangentAlgebra.{u, v} k A P
    letI : SMulCommClass P.left A A := ⟨by
      intro p a b
      simp only [Algebra.smul_def, smul_eq_mul, RingHom.algebraMap_toAlgebra]
      exact mul_left_comm _ _ _⟩
    let ΩP := ModuleCat.of P.left (KaehlerDifferential k P.left)
    let e := (ModuleCat.extendScalarsComp P.hom.hom.toRingHom g.hom.toRingHom).app ΩP
    have h := ModuleCat.extendScalarsComp_hom_app_one_tmul
      P.hom.hom.toRingHom g.hom.toRingHom ΩP (KaehlerDifferential.D k P.left p)
    change e.inv.hom
        ((1 : B) ⊗ₜ[A,g.hom.toRingHom]
          ((1 : A) ⊗ₜ[P.left,P.hom.hom.toRingHom] KaehlerDifferential.D k P.left p)) =
      (1 : B) ⊗ₜ[P.left,g.hom.toRingHom.comp P.hom.hom.toRingHom]
        KaehlerDifferential.D k P.left p
    let N : ModuleCat.{max u v} A := (ModuleCat.extendScalars P.hom.hom.toRingHom).obj ΩP
    let z : N := (1 : A) ⊗ₜ[P.left,P.hom.hom.toRingHom] KaehlerDifferential.D k P.left p
    have h' : e.hom.hom
        ((1 : B) ⊗ₜ[P.left,g.hom.toRingHom.comp P.hom.hom.toRingHom]
          KaehlerDifferential.D k P.left p) =
        ((1 : B) ⊗ₜ[A,g.hom.toRingHom] z) := h
    let x : (ModuleCat.extendScalars
        (g.hom.toRingHom.comp P.hom.hom.toRingHom)).obj ΩP :=
      (1 : B) ⊗ₜ[P.left,g.hom.toRingHom.comp P.hom.hom.toRingHom]
        KaehlerDifferential.D k P.left p
    have hInv := congrArg (fun f => f.hom x) e.hom_inv_id
    exact (congrArg e.inv.hom h'.symm).trans hInv
  exact NatIso.ofComponents c (by
    intro P Q f
    letI : Algebra P.left A := P.hom.hom.toRingHom.toAlgebra
    letI : IsScalarTower k P.left A := IsScalarTower.of_algHom P.hom.hom
    apply ((ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom).homEquiv _ _).injective
    apply ModuleCat.hom_ext
    apply KaehlerDifferential.coefficient_hom_ext k P.left A
    intro p
    change (c Q).hom.hom
        (((ModuleCat.extendScalars g.hom.toRingHom).map (cotangentMap.{u, v} k A f)).hom
          ((1 : B) ⊗ₜ[A,g.hom.toRingHom] cotangentTensor.{u, v} k A P 1 p)) =
      (cotangentMap.{u, v} k B ((Over.map g).map f)).hom
        ((c P).hom.hom
          ((1 : B) ⊗ₜ[A,g.hom.toRingHom] cotangentTensor.{u, v} k A P 1 p))
    rw [ModuleCat.ExtendScalars.map_tmul, cotangentMap_tensor]
    have hQ := unit Q (f.left.hom p)
    have hP := unit P p
    have hMap := cotangentMap_tensor.{u, v} k B ((Over.map g).map f) (1 : B) p
    exact hQ.trans
      (hMap.symm.trans (congrArg (cotangentMap.{u, v} k B ((Over.map g).map f)).hom hP.symm)))

end CommAlgCat

end
