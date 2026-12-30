/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.NisnevichTransferModels
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Representable presheaves with finite transfers

Apply the integral linear Yoneda embedding to the category of finite correspondences
and lift its values to the universe of transfer presheaves. The hom groups use the
supplied preadditive structure, so we identify their addition with that of integral
cycles coefficient by coefficient. Both actions are then composition of cycles by definition.
-/

@[expose] public noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
open MathlibExt.AlgebraicGeometry.NisnevichTransferModels

/-- The source represented presheaves retain their actual finite-correspondence actions. -/
def finite_transfer_representable_system (k : Type) [Field k]
    (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G]
    [CorrespondenceAdditivity D G] : RepresentableSystem D G :=
  let Y := linearYoneda ℤ (CorrespondenceObject D G)
  let L := ModuleCat.uliftFunctor.{1, 0} ℤ
  let F := (IsAdditiveTransferPresheaf D G).lift (Y ⋙ (Functor.whiskeringRight _ _ _).obj L)
    (fun X => inferInstanceAs (((Y.obj X) ⋙ L).Additive))
  let e (U X : CorrespondenceObject D G) : (U ⟶ X) ≃+ Cycles U.scheme X.scheme :=
    { toEquiv := Equiv.refl _
      map_add' := fun a b => Finsupp.ext (CorrespondenceAdditivity.add_coeff U X a b) }
  { functor := F
    model := fun X =>
      { object := F.obj X
        valueIso := fun U => L.mapIso (e U X).toIntLinearEquiv.toModuleIso
        action_eq := fun _ _ _ _ => rfl }
    object_eq := fun _ => rfl
    target_eq := fun _ _ _ _ _ => rfl }
