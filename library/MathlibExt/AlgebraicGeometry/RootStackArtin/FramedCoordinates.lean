/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootScalars
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedObjects

/-!
# Coordinates for isomorphisms of roots

Frames for two root lines identify section-preserving, power-compatible arrows with units
satisfying two equations in global sections.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace FramedCoordinates
open CategoryTheory Opposite _root_.AlgebraicGeometry RootScalars
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries MathlibExt.AlgebraicGeometry.RootStacks
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
universe u
variable {T : Scheme.{u}} {L : T.Modules} {s : Section L} {n : ℕ}

/-- The section in a chosen frame of the root line. -/
def sectionCoord (M : RootObject L s n) (e : structureModule T ≅ M.module) : Γ(T, ⊤) :=
  scalar T (.of (M.rootSection ≫ e.inv))

/-- A basis of the root line induces a basis of the line whose root is taken. -/
def powerBasis (M : RootObject L s n) (e : structureModule T ≅ M.module) : structureModule T
    ≅ L := by
  have hi := FramedObjects.isIso_powerId T n
  exact asIso (sectionPower (𝟙 (structureModule T)) n) ≪≫ (powerFunctor T n).mapIso e ≪≫ M.powerIso

/-- The induced basis evaluates the tensor power of the chosen frame. -/
lemma powerBasis_hom (M : RootObject L s n) (e : structureModule T ≅ M.module) :
    (powerBasis M e).hom = sectionPower e.hom n ≫ M.powerIso.hom := by
  change _ ≫ _ ≫ _ = _
  rw [← Category.assoc]
  congr 1
  change sectionPower (𝟙 (structureModule T)) n ≫ powerMap e.hom n = sectionPower e.hom n
  simpa only [Category.id_comp] using (sectionPower_natural (𝟙 _) e.hom n).symm

/-- The unique unit identifying two bases of the same line. -/
def ratio {M : T.Modules} (e f : structureModule T ≅ M) : Γ(T, ⊤)ˣ :=
  Units.mapEquiv (scalar T) ((Aut.unitsEndEquivAut _).symm (Aut.of (e ≪≫ f.symm)))

/-- Automorphisms of the unit sheaf are precisely invertible global functions. -/
def unitEquiv (T : Scheme.{u}) : (structureModule T ≅ structureModule T) ≃ Γ(T, ⊤)ˣ :=
  (Aut.isoEquiv.symm.trans (Aut.unitsEndEquivAut _).symm.toEquiv).trans (Units.mapEquiv
    (scalar T)).toEquiv

/-- The value of a unit automorphism is the scalar of its forward map. -/
lemma unitEquiv_val (z : structureModule T ≅ structureModule T) :
    (unitEquiv T z).val = scalar T (.of z.hom) := rfl

/-- The ratio of two frames is the scalar obtained by composing with the inverse frame. -/
lemma ratio_val {M : T.Modules} (e f : structureModule T ≅ M) :
    (ratio e f).val = scalar T (.of (e.hom ≫ f.inv)) := rfl

private lemma coord_mul (g h : End (structureModule T)) :
    scalar T g * scalar T h = scalar T (.of (h.asHom ≫ g.asHom)) := (map_mul (scalar T) g h).symm

variable (M N : RootObject L s n) (e : structureModule T ≅ M.module) (f : structureModule T
    ≅ N.module)

/-- Turn an invertible scalar into an isomorphism between the two framed modules. -/
def toIso (z : Γ(T, ⊤)ˣ) : M.module ≅ N.module := e.symm ≪≫ (unitEquiv T).symm z ≪≫ f

variable {M N e f} in
/-- An isomorphism preserves the root section precisely when its scalar preserves its coordinate. -/
lemma section_test {z : Γ(T, ⊤)ˣ} :
    M.rootSection ≫ (toIso M N e f z).hom = N.rootSection ↔
      (z : Γ(T, ⊤)) * sectionCoord M e = sectionCoord N f := by
  let i := (unitEquiv T).symm z
  have hz : scalar T (.of i.hom) = z.val := congrArg Units.val ((unitEquiv T).apply_symm_apply z)
  rw [← hz]
  unfold sectionCoord
  rw [coord_mul, EmbeddingLike.apply_eq_iff_eq, End.ext_iff]
  change M.rootSection ≫ e.inv ≫ i.hom ≫ f.hom = N.rootSection ↔
    (M.rootSection ≫ e.inv) ≫ i.hom = N.rootSection ≫ f.inv
  rw [f.eq_comp_inv]
  simp only [Category.assoc]

private lemma action_on_frame (z : Γ(T, ⊤)ˣ) :
    sectionPower e.hom n ≫ powerMap (toIso M N e f z).hom n =
      (End.of ((unitEquiv T).symm z).hom ^ n).asHom ≫ sectionPower f.hom n := by
  let i := (unitEquiv T).symm z
  rw [← sectionPower_natural]
  have h : e.hom ≫ (toIso M N e f z).hom = i.hom ≫ f.hom := e.hom_inv_id_assoc _
  rw [h, sectionPower_natural, FramedObjects.sectionPower_scalar T (End.of i.hom), Category.assoc]
  have hf := sectionPower_natural (𝟙 _) f.hom n
  rw [Category.id_comp] at hf
  rw [← hf]

variable {M N e f} in
/-- An isomorphism preserves the power identification precisely when its scalar satisfies the
power equation. -/
lemma power_test {z : Γ(T, ⊤)ˣ} :
    powerMap (toIso M N e f z).hom n ≫ N.powerIso.hom = M.powerIso.hom ↔
      (z.val ^ n) = (ratio (powerBasis M e) (powerBasis N f)).val := by
  let i := (unitEquiv T).symm z
  have hz : scalar T (.of i.hom) = z.val := congrArg Units.val ((unitEquiv T).apply_symm_apply z)
  have hp := FramedObjects.isIso_powerId T n
  let j := asIso (sectionPower (𝟙 (structureModule T)) n) ≪≫ (powerFunctor T n).mapIso e
  have hj : j.hom = sectionPower e.hom n := by
    have hn := sectionPower_natural (𝟙 _) e.hom n
    rw [Category.id_comp] at hn
    exact hn.symm
  rw [← hz, ← map_pow, ratio_val, EmbeddingLike.apply_eq_iff_eq, End.ext_iff]
  change _ ↔ (End.of i.hom ^ n).asHom = (powerBasis M e).hom ≫ (powerBasis N f).inv
  have hc : (j.hom ≫ powerMap (toIso M N e f z).hom n ≫ N.powerIso.hom = j.hom ≫ M.powerIso.hom) ↔
      powerMap (toIso M N e f z).hom n ≫ N.powerIso.hom = M.powerIso.hom := cancel_epi j.hom
  rw [(powerBasis N f).eq_comp_inv, ← hc, hj]
  erw [← Category.assoc (sectionPower e.hom n) (powerMap (toIso M N e f z).hom n),
    action_on_frame, Category.assoc, powerBasis_hom, powerBasis_hom]
  rfl

/-- Root arrows between two framed objects are units satisfying both coordinate equations. -/
def homCoords : RootObject.Hom M N ≃
    {z : Γ(T, ⊤)ˣ // z.val * sectionCoord M e = sectionCoord N f ∧
      z.val ^ n = (ratio (powerBasis M e) (powerBasis N f)).val} := by
  let c (h : M.module ≅ N.module) := unitEquiv T (e ≪≫ h ≪≫ f.symm)
  have left (h : M.module ≅ N.module) : toIso M N e f (c h) = h := by
    simp [toIso, c]
  have right (z : Γ(T, ⊤)ˣ) : c (toIso M N e f z) = z := by simp [toIso, c]
  refine {
    toFun := fun h ↦ ⟨c h.iso, (section_test (e := e) (f := f)).1 ?_,
      (power_test (e := e) (f := f)).1 ?_⟩
    invFun := fun z ↦ ⟨toIso M N e f z.val, (section_test (e := e) (f := f)).2 z.2.1,
      (power_test (e := e) (f := f)).2 z.2.2⟩
    left_inv := fun h ↦ RootObject.Hom.ext (left h.iso)
    right_inv := fun z ↦ Subtype.ext (right z.val) }
  · rw [left]; exact h.section_compat
  · rw [left]; exact h.power

end FramedCoordinates
end AlgebraicGeometry.RootStackArtin
