/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFPointedRefinements

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

-- Two labels giving the same generator over a pulled chart coincide after one
-- source refinement at the projected point.
example {X T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) (f : T ⟶ X) [HasInverseImage f] (A : MonoidSheaf X)
    (U : X.Etale) (v : (Scheme.pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj U))
    (x y : A.obj.obj (op U)) (e : generator f A U x = generator f A U y) :
    ∃ (D : X.Etale) (r : D ⟶ U), A.obj.map r.op x = A.obj.map r.op y := by
  let u := (liftEquiv s f U).symm v
  let Φ := Scheme.pointSmallEtale (s ≫ f)
  have he : Φ.toPresheafFiber U u A.obj x = Φ.toPresheafFiber U u A.obj y := by
    apply (ConcreteCategory.bijective_of_isIso (germIso s f A).hom).1
    dsimp only [Φ]
    rw [germIso_generator, germIso_generator, e]
  obtain ⟨D, r, t, d, hr, ht, h⟩ := common_label Φ A u u x y he
  obtain ⟨W, k, _, _, hk⟩ := equalize Φ r t d (hr.trans ht.symm)
  refine ⟨W, k ≫ r, ?_⟩
  conv_rhs => rw [hk]
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h]
