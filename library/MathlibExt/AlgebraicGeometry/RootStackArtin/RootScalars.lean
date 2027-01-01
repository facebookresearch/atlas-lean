/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStacks

/-!
# Scalars and the pulled-back structure sheaf

Evaluation at one identifies endomorphisms of the structure sheaf with regular functions. The
adjunction characterizing module pullback gives the restriction formula and the
compositionality of the unit frame. The scalar calculation generalizes
`ScalingParameterTheory` and `GenericSectionMaps` to arbitrary universes.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootScalars
open CategoryTheory Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
universe u

/-- Unit endomorphisms have scalars in the ring of global sections, in any universe. -/
def value {T : Scheme.{u}} (e : End (structureModule T)) : Γ(T, ⊤) :=
  (e.asHom.val.app (op ⊤)).hom (1 : Γ(T, ⊤))

/-- The compatible family of restrictions of a global regular function. -/
def sectionsFromTop {T : Scheme.{u}} (a : Γ(T, ⊤)) : (structureModule T).sections :=
  (structureModule T).val.sectionsMk (fun V ↦ (T.presheaf.map V.unop.leTop.op) a) (by
    intro V W f
    change T.presheaf.map f (T.presheaf.map _ a) = _
    rw [← T.presheaf.map_comp_apply]; rfl)

/-- Evaluation at one on the whole scheme identifies composition with multiplication. -/
def scalar (T : Scheme.{u}) : End (structureModule T) ≃* Γ(T, ⊤) where
  toFun := value
  invFun a := .of ((structureModule T).unitHomEquiv.symm (sectionsFromTop a))
  left_inv e := by
    apply End.ext
    apply (structureModule T).unitHomEquiv.injective
    change (structureModule T).unitHomEquiv ((structureModule T).unitHomEquiv.symm _) = _
    rw [Equiv.apply_symm_apply]
    ext V
    have h := PresheafOfModules.naturality_apply e.asHom.val V.unop.leTop.op (1 : Γ(T, ⊤))
    exact h.symm.trans (congrArg ((e.asHom.val.app V).hom) (map_one
      (T.presheaf.map V.unop.leTop.op).hom))
  right_inv a := by
    change ((structureModule T).unitHomEquiv ((structureModule T).unitHomEquiv.symm _)).val (op ⊤)
      = a
    rw [Equiv.apply_symm_apply]
    change (T.presheaf.map (𝟙 _)) a = a
    exact ConcreteCategory.congr_hom (T.presheaf.map_id _) a
  map_mul' e f := by
    let E : Γ(T, ⊤) →ₗ[Γ(T, ⊤)] Γ(T, ⊤) := (e.asHom.val.app (op ⊤)).hom
    change E (value f) = E 1 * value f
    calc
      _ = E (value f • (1 : Γ(T, ⊤))) := by rw [smul_eq_mul, mul_one]
      _ = _ := by rw [E.map_smul, smul_eq_mul, mul_comm]

/-- The pullback of the structure module has its canonical basis. -/
def basis {V T : Scheme.{u}} (p : V ⟶ T) :
    structureModule V ≅ (Scheme.Modules.pullback p).obj (structureModule T) := by
  have rightAdj : (SheafOfModules.pushforward p.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward p).IsRightAdjoint
  exact (asIso (SheafOfModules.pullbackObjUnitToUnit p.toRingCatSheafHom)).symm

/-- The structure-sheaf arrow adjoint to the unit comparison for pullback. -/
abbrev unitPush {V T : Scheme.{u}} (p : V ⟶ T) :
    structureModule T ⟶ (Scheme.Modules.pushforward p).obj (structureModule V) :=
  SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom

private lemma adj_basis {V T : Scheme.{u}} (p : V ⟶ T) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _) (basis p).inv = unitPush p :=
  Equiv.apply_symm_apply ..

/-- Pulling back multiplication on the unit sheaf pulls its scalar back by the actual map on
regular functions. -/
lemma scalar_pull {V T : Scheme.{u}} (p : V ⟶ T) (e : End (structureModule T)) :
    scalar V (.of ((basis p).hom ≫ (Scheme.Modules.pullback p).map e.asHom ≫ (basis p).inv)) =
      p.appTop (scalar T e) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let P := Scheme.Modules.pullback p
  let B := Scheme.Modules.pushforward p
  let i := basis p
  let z := i.hom ≫ P.map e.asHom ≫ i.inv
  have comm : i.inv ≫ z = P.map e.asHom ≫ i.inv := i.inv_hom_id_assoc _
  have h : unitPush p ≫ B.map z = e.asHom ≫ unitPush p := by
    have H := congrArg (adj.homEquiv (structureModule T) (structureModule V)) comm
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, adj_basis] at H
    exact H
  let ev (k : structureModule T ⟶ B.obj (structureModule V)) :=
    (k.val.app (op ⊤)).hom (1 : Γ(T, ⊤))
  have hv := congrArg ev h
  change (z.val.app (op (p ⁻¹ᵁ ⊤))).hom ((p.app ⊤).hom 1) = (p.app ⊤).hom (value e) at hv
  rw [map_one] at hv
  exact hv

private lemma mate_hom {C D : Type*} [Category C] [Category D] {A B : C ⥤ D} {M N : D ⥤ C}
    (a : A ⊣ M) (b : B ⊣ N) (e : B ⟶ A) {c : C} {d : D} (k : A.obj c ⟶ d) :
    b.homEquiv _ _ (e.app c ≫ k) = a.homEquiv _ _ k ≫ (conjugateEquiv a b e).app d := by
  rw [a.homEquiv_unit, b.homEquiv_unit, N.map_comp, Category.assoc,
    (conjugateEquiv a b e).naturality,
    ← Category.assoc (a.unit.app c), unit_conjugateEquiv, Category.assoc]

private lemma unitPush_comp {W V T : Scheme.{u}} (k : W ⟶ V) (a : V ⟶ T) :
    unitPush (k ≫ a) = (unitPush a ≫ (Scheme.Modules.pushforward a).map (unitPush k)) ≫
      (Scheme.Modules.pushforwardComp k a).hom.app (structureModule W) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Z
  rfl

private lemma iter_basis {W V T : Scheme.{u}} (k : W ⟶ V) (a : V ⟶ T) :
    (((Scheme.Modules.pullbackPushforwardAdjunction a).comp
      (Scheme.Modules.pullbackPushforwardAdjunction k)).homEquiv (structureModule T)
        (structureModule W))
      ((Scheme.Modules.pullback k).map (basis a).inv ≫ (basis k).inv) =
    unitPush a ≫ (Scheme.Modules.pushforward a).map (unitPush k) := by
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
  erw [(Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv_naturality_left,
    adj_basis k, (Scheme.Modules.pullbackPushforwardAdjunction a).homEquiv_naturality_right,
    adj_basis a]

/-- The chosen basis of the pulled-back structure sheaf respects composition. -/
lemma basis_comp {W V T : Scheme.{u}} (k : W ⟶ V) (a : V ⟶ T) :
    basis (k ≫ a) = basis k ≪≫ (Scheme.Modules.pullback k).mapIso (basis a) ≪≫
      (Scheme.Modules.pullbackComp k a).app (structureModule T) := by
  let A := (Scheme.Modules.pullbackPushforwardAdjunction a).comp
    (Scheme.Modules.pullbackPushforwardAdjunction k)
  let B := Scheme.Modules.pullbackPushforwardAdjunction (k ≫ a)
  let c := Scheme.Modules.pullbackComp k a
  let z := (Scheme.Modules.pullback k).map (basis a).inv ≫ (basis k).inv
  have h := mate_hom A B c.inv z
  erw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, iter_basis k a, ← unitPush_comp] at h
  apply Iso.ext_inv
  apply (B.homEquiv (structureModule T) (structureModule W)).injective
  change B.homEquiv _ _ (basis (k ≫ a)).inv =
    B.homEquiv _ _ ((c.inv.app _ ≫ (Scheme.Modules.pullback k).map (basis a).inv) ≫ (basis k).inv)
  rw [Category.assoc]
  exact (adj_basis _).trans h.symm

end RootScalars
end AlgebraicGeometry.RootStackArtin
