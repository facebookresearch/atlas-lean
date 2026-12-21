/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone

@[expose] public section

/-!
# Tests for the cone of a map of DG modules

The cone model built for an arbitrary map of right DG modules: its value at each point is the
pointwise mapping cone, its action is the diagonal one, and its inclusion and projection are the
pointwise `mappingCone.inr` and `mappingCone.fst`.
-/

namespace MathlibExtTest.CategoryTheory.DGModuleCone

open _root_.CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex

universe u

variable {k : Type u} [CommRing k] {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N)

/-- The cone model's module is the cone module. -/
example : (coneModelOfMap f).module = coneModule f := rfl

/-- The value of the cone at a point is the pointwise mapping cone. -/
example (x : Cᵒᵖ) :
    (coneModule f).toEnrichedFunctor.obj x = CochainComplex.mappingCone (moduleComponent f x) :=
  rfl

/-- The inclusion of the cone model is the inclusion built from `mappingCone.inr`. -/
example : (coneModelOfMap f).inclusion = coneInclusion f := rfl

/-- The projection of the cone model is the one built from `mappingCone.fst`. -/
example : (coneModelOfMap f).projection = coneProjection f := rfl

/-- The inclusion is componentwise `mappingCone.inr`, which is what `inclusion_eq` records. -/
example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (coneModelOfMap f).inclusion x).f r ≫
        ((coneModelOfMap f).valueIso x).hom.f r =
      (CochainComplex.mappingCone.inr (moduleComponent f x)).f r :=
  (coneModelOfMap f).inclusion_eq x r

/-- The projection is componentwise `mappingCone.fst`, which is what `projection_eq`
records. -/
example (x : Cᵒᵖ) (r : ℤ) :
    (DGFunctor.dgApp k 1 x (coneModelOfMap f).projection : Cochain _ _ 1).v r (r + 1) rfl =
      ((coneModelOfMap f).valueIso x).hom.f r ≫
        (CochainComplex.mappingCone.fst (moduleComponent f x)).val.v r (r + 1) rfl :=
  (coneModelOfMap f).projection_eq x r


/-- The projection is closed. -/
example : dgDifferential k 1 (coneModelOfMap f).projection = 0 :=
  (coneModelOfMap f).projection_closed

/-- The action of the cone model is the diagonal action of the framework. -/
example (x y : Cᵒᵖ) (p r : ℤ) (a : DGHom k p x y) :
    ((coneModelOfMap f).module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r (r + p) rfl ≫
        ((coneModelOfMap f).valueIso y).hom.f (r + p) =
      ((coneModelOfMap f).valueIso x).hom.f r ≫ coneActionDegree f x y p r a :=
  (coneModelOfMap f).action_eq x y p r a

/-- The action of the identity is the identity. -/
example (x : Cᵒᵖ) :
    coneCochain f x x 0 (dgId k x) = dgId k (CochainComplex.mappingCone (moduleComponent f x)) :=
  coneCochain_dgId f x

/-- The action of a composite is the composite of the actions. -/
example (x y z : Cᵒᵖ) {p q n : ℤ} (a : DGHom k p x y) (b : DGHom k q y z) (h : p + q = n) :
    coneCochain f x z n (dgComp k a b h) =
      dgComp k (coneCochain f x y p a) (coneCochain f y z q b) h :=
  coneCochain_dgComp f x y z a b h

/-- The action commutes with the differential. -/
example (x y : Cᵒᵖ) (p : ℤ) (a : DGHom k p x y) :
    coneCochain f x y (p + 1) (dgDifferential k p a) =
      dgDifferential k p (coneCochain f x y p a) :=
  coneCochain_dgDifferential f x y p a

/-- The inclusion of the target lands in the kernel of the projection: the two blocks of the
cone are complementary. -/
example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (coneInclusion f) x).f r ≫
        (CochainComplex.mappingCone.fst (moduleComponent f x)).val.v r (r + 1) rfl = 0 := by
  rw [show (moduleComponent (coneInclusion f) x).f r =
      (CochainComplex.mappingCone.inr (moduleComponent f x)).f r from
    (coneModelOfMap f).inclusion_eq x r]
  exact CochainComplex.mappingCone.inr_f_fst_v (moduleComponent f x) r (r + 1) rfl

/-- The cone action carries the Koszul sign on the source block: restricted along `inl`, it is
the action on `M` followed by `inl`, times `(-1)^p`. -/
example (x y : Cᵒᵖ) (p r : ℤ) (a : DGHom k p x y) :
    (CochainComplex.mappingCone.inl (moduleComponent f x)).v (r + 1) r (by omega) ≫
        coneAction f x y p r (r + p) rfl a =
      p.negOnePow •
        ((M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (r + 1) (r + p + 1) (by omega) ≫
          (CochainComplex.mappingCone.inl (moduleComponent f y)).v (r + p + 1) (r + p)
            (by omega)) := by
  rw [coneAction]
  simp only [Preadditive.comp_add, Linear.units_smul_comp,
    Linear.comp_units_smul, CochainComplex.mappingCone.inl_v_fst_v_assoc,
    CochainComplex.mappingCone.inl_v_snd_v_assoc, Limits.zero_comp,
    add_zero, ]

/-- The same, in degree one, where the sign is `-1`. -/
example (x y : Cᵒᵖ) (r : ℤ) (a : DGHom k 1 x y) :
    (CochainComplex.mappingCone.inl (moduleComponent f x)).v (r + 1) r (by omega) ≫
        coneAction f x y 1 r (r + 1) rfl a =
      -((M.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v (r + 1) (r + 1 + 1) (by omega) ≫
          (CochainComplex.mappingCone.inl (moduleComponent f y)).v (r + 1 + 1) (r + 1)
            (by omega)) := by
  rw [coneAction]
  simp only [Preadditive.comp_add,
    CochainComplex.mappingCone.inl_v_fst_v_assoc,
    CochainComplex.mappingCone.inl_v_snd_v_assoc, Limits.zero_comp,
    add_zero, Int.negOnePow_one, Units.neg_smul, one_smul,
    Preadditive.neg_comp, Preadditive.comp_neg]

end MathlibExtTest.CategoryTheory.DGModuleCone

end
