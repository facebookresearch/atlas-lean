/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import MathlibExt.AlgebraicGeometry.DFLineScalarDescent

/-!
# Compatible local frames on flat charts

Apply the flat equalizer calculation to the global sections of an affine chart. Naturality
on test schemes identifies the resulting equation on rings with the equation on the chart.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {X Y : Scheme.{u}} {π : Y ⟶ X}

/-- A scalar on each pair of maps to a chart over the same base map, functorial in the
test scheme, normalized on the diagonal and satisfying the cocycle identity. -/
structure ScalarCocycle (π : Y ⟶ X) where
  coeff : ∀ {Z : Scheme.{u}} (a b : Z ⟶ Y), a ≫ π = b ≫ π → Γ(Z, ⊤)
  naturality : ∀ {Z W : Scheme.{u}} (a b : Z ⟶ Y) (h : a ≫ π = b ≫ π) (i : W ⟶ Z),
    i.appTop (coeff a b h) = coeff (i ≫ a) (i ≫ b) (by simp [h])
  diagonal : ∀ {Z : Scheme.{u}} (a : Z ⟶ Y), coeff a a rfl = 1
  trans : ∀ {Z : Scheme.{u}} (a b c : Z ⟶ Y) (h : a ≫ π = b ≫ π) (k : b ≫ π = c ≫ π),
    coeff a b h * coeff b c k = coeff a c (h.trans k)

namespace ScalarCocycle

section Affine

variable [IsAffine Y] [IsAffine X] (π)
variable [Algebra Γ(X, ⊤) Γ(Y, ⊤)] (ha : algebraMap Γ(X, ⊤) Γ(Y, ⊤) = π.appTop.hom)

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra Γ(X, ⊤) B] [Algebra Γ(X, ⊤) C]

private def point (a : Γ(Y, ⊤) →ₐ[Γ(X, ⊤)] B) : Spec (.of B) ⟶ Y :=
  Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Y.isoSpec.inv

include ha in
private lemma point_comp (a : Γ(Y, ⊤) →ₐ[Γ(X, ⊤)] B) :
    point a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) B)) ≫ X.isoSpec.inv := by
  rw [point, Category.assoc, ← isoSpec_inv_naturality, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  change a.toRingHom.comp π.appTop.hom = _
  rw [← ha]
  exact RingHom.ext (fun r => a.commutes r)

omit [IsAffine X] in
private lemma point_naturality (a : Γ(Y, ⊤) →ₐ[Γ(X, ⊤)] B) (f : B →ₐ[Γ(X, ⊤)] C) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ point a = point (f.comp a) := by
  rw [point, ← Category.assoc, ← Spec.map_comp]
  rfl

variable {π} (g : ScalarCocycle π)

private def coord (a b : Γ(Y, ⊤) →ₐ[Γ(X, ⊤)] B) : B :=
  (ΓSpecIso (.of B)).hom (g.coeff (point a) (point b) (by rw [point_comp π ha, point_comp π ha]))

private lemma coord_map (a b : Γ(Y, ⊤) →ₐ[Γ(X, ⊤)] B) (f : B →ₐ[Γ(X, ⊤)] C) :
    f (g.coord ha a b) = g.coord ha (f.comp a) (f.comp b) := by
  unfold coord
  refine (ConcreteCategory.congr_hom (ΓSpecIso_naturality
    (CommRingCat.ofHom f.toRingHom)).symm _).trans ?_
  rw [ConcreteCategory.comp_apply, g.naturality]
  congr 1
  simp only [point_naturality]

end Affine

variable (g : ScalarCocycle π)

/-- On a flat map of affine schemes, every point of the chart belongs to the basic open
of some global function satisfying the scalar cocycle equation on all tests. -/
private theorem exists_compatible [IsAffine Y] [IsAffine X] [Flat π] (y : Y) :
    ∃ x : Γ(Y, ⊤), y ∈ Y.basicOpen x ∧ ∀ {Z : Scheme.{u}} (a b : Z ⟶ Y)
      (h : a ≫ π = b ≫ π), a.appTop x = g.coeff a b h * b.appTop x := by
  let p := Y.toSpecΓ y
  let : Algebra Γ(X, ⊤) Γ(Y, ⊤) := π.appTop.hom.toAlgebra
  have ha : algebraMap Γ(X, ⊤) Γ(Y, ⊤) = π.appTop.hom := rfl
  have : Module.Flat Γ(X, ⊤) Γ(Y, ⊤) :=
    RingHom.flat_algebraMap_iff.mp (show (algebraMap Γ(X, ⊤) Γ(Y, ⊤)).Flat from π.flat_appTop)
  obtain ⟨x, hx, he⟩ := exists_scalar_of_flat_cocycle (R := Γ(X, ⊤)) (S := Γ(Y, ⊤))
    (fun a b => g.coord ha a b) (fun a b f => g.coord_map ha a b f)
    (by intros; simp [coord, g.diagonal])
    (by intros; unfold coord; rw [← map_mul, g.trans]) p.asIdeal p.isPrime.ne_top
  refine ⟨x, ?_, ?_⟩
  · rw [← Y.toSpecΓ_preimage_basicOpen]
    exact hx
  intro Z a b h
  let : Algebra Γ(X, ⊤) Γ(Z, ⊤) := (a ≫ π).appTop.hom.toAlgebra
  let k (d : Z ⟶ Y) (hd : a ≫ π = d ≫ π) : Γ(Y, ⊤) →ₐ[Γ(X, ⊤)] Γ(Z, ⊤) :=
    { d.appTop.hom with
      commutes' := fun r => ConcreteCategory.congr_hom
        (show π.appTop ≫ d.appTop = (a ≫ π).appTop by rw [hd, Hom.comp_appTop]) r }
  have fac (d : Z ⟶ Y) (hd : a ≫ π = d ≫ π) : Z.toSpecΓ ≫ point (k d hd) = d := by
    change Z.toSpecΓ ≫ Spec.map d.appTop ≫ Y.isoSpec.inv = d
    rw [← Category.assoc, ← toSpecΓ_naturality, Category.assoc, toSpecΓ_isoSpec_inv,
      Category.comp_id]
  refine (he (k a rfl) (k b h)).trans ?_
  unfold coord
  erw [← Z.toSpecΓ_appTop, g.naturality]
  simp only [fac]
  rfl

private def restrict (U : X.Opens) (V : Y.Opens) (hv : V ≤ π ⁻¹ᵁ U) :
    ScalarCocycle (π.resLE U V hv) where
  coeff a b h := g.coeff (a ≫ V.ι) (b ≫ V.ι) (by
    rw [Category.assoc, Category.assoc, ← Hom.resLE_comp_ι π hv, ← Category.assoc, h,
      Category.assoc])
  naturality a b h i := by rw [g.naturality]; simp only [Category.assoc]
  diagonal a := g.diagonal _
  trans a b c h k := g.trans _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- For a flat chart and a scalar cocycle, each point of the chart has an open neighborhood
with an invertible function satisfying the cocycle equation on its self-overlap. -/
theorem exists_compatible_unit [Flat π] (y : Y) :
    ∃ (W : Scheme.{u}) (i : W ⟶ Y), IsOpenImmersion i ∧ y ∈ Set.range i ∧
      ∃ x : Γ(W, ⊤), IsUnit x ∧ ∀ {Z : Scheme.{u}} (a b : Z ⟶ W)
        (h : (a ≫ i) ≫ π = (b ≫ i) ≫ π),
        a.appTop x = g.coeff (a ≫ i) (b ≫ i) h * b.appTop x := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show π y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hv, sub⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ π ⁻¹ᵁ U from hy)
  change V ≤ π ⁻¹ᵁ U at sub
  have : IsAffine (U : Scheme) := hU
  have : IsAffine (V : Scheme) := hV
  obtain ⟨x, hx, he⟩ := (g.restrict U V sub).exists_compatible ⟨y, hv⟩
  let D := (V : Scheme).basicOpen x
  refine ⟨D, D.ι ≫ V.ι, inferInstance, ⟨⟨⟨y, hv⟩, hx⟩, rfl⟩, D.ι.appTop x, ?_, ?_⟩
  · let m := (V : Scheme).presheaf.map (homOfLE (D.ι_image_le ⊤)).op
    have hu := ((V : Scheme).toRingedSpace.isUnit_res_basicOpen x).map m.hom
    rw [Opens.ι_appTop]
    change IsUnit (m ((V : Scheme).presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op x)) at hu
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hu
    exact hu
  intro Z a b h
  have eq : (a ≫ D.ι) ≫ π.resLE U V sub = (b ≫ D.ι) ≫ π.resLE U V sub := by
    apply (cancel_mono U.ι).mp
    simpa only [Category.assoc, Hom.resLE_comp_ι] using h
  have e := he _ _ eq
  simp only [restrict, Hom.comp_appTop, ConcreteCategory.comp_apply, Category.assoc] at e
  exact e

end ScalarCocycle
end AlgebraicGeometry.Scheme
