/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Points of an affine base change

Pulling an affine scheme back along the affinization of a parameter scheme represents algebra
maps to the global sections of arbitrary schemes over that parameter.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RelativeAffinePoints
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Algebra Γ(T, ⊤) A]

/-- The relative affine scheme obtained by base change from the affinization. -/
abbrev schemeOver : Over T := Over.mk (pullback.snd (Spec.algebraMap Γ(T, ⊤) A) T.toSpecΓ)

/-- The algebra structure on test functions induced by the structure map. -/
abbrev algebraOn (W : Over T) : Algebra Γ(T, ⊤) Γ(W.left, ⊤) := W.hom.appTop.hom.toAlgebra

/-- Algebra maps to global functions on a test scheme. -/
abbrev AlgebraPoint (W : Over T) := @AlgHom Γ(T, ⊤) A Γ(W.left, ⊤) _ _ _ _ (algebraOn T W)

/-- The projection of a test point to the affine spectrum. -/
def first {W : Over T} (g : W ⟶ schemeOver T A) :=
  g.left ≫ pullback.fst (Spec.algebraMap Γ(T, ⊤) A) T.toSpecΓ

/-- The two composites to the affinization agree. -/
lemma first_over {W : Over T} (g : W ⟶ schemeOver T A) :
    first T A g ≫ Spec.algebraMap Γ(T, ⊤) A = W.hom ≫ T.toSpecΓ := by
  unfold first
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact (Over.w g) =≫ _

/-- Extract the algebra map of a point of the relative affine scheme. -/
def point {W : Over T} (g : W ⟶ schemeOver T A) : AlgebraPoint T A W := by
  letI alg := algebraOn T W
  let ι := CommRingCat.ofHom (algebraMap Γ(T, ⊤) A)
  let φ := (Scheme.ΓSpecIso (.of A)).inv ≫ (first T A g).appTop
  refine { φ.hom with commutes' := ?_ }
  have h : ι ≫ φ = W.hom.appTop := calc
    _ = (Scheme.ΓSpecIso Γ(T, ⊤)).inv ≫ (first T A g ≫ Spec.map ι).appTop :=
      Scheme.ΓSpecIso_inv_naturality_assoc ι _
    _ = _ := by rw [first_over, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h

/-- The relative scheme-valued point associated with an algebra homomorphism. -/
def liftPoint {W : Over T} (g : AlgebraPoint T A W) : W ⟶ schemeOver T A := by
  letI alg := algebraOn T W
  let φ := CommRingCat.ofHom g.toRingHom
  let ι := CommRingCat.ofHom (algebraMap Γ(T, ⊤) A)
  let k := ΓSpec.adjunction.homEquiv W.left (op (.of A)) φ.op
  refine Over.homMk (pullback.lift k W.hom ?_) (pullback.lift_snd ..)
  apply ext_to_Spec
  change (Scheme.ΓSpecIso Γ(T, ⊤)).inv ≫ (k ≫ Spec.map ι).appTop =
    (Scheme.ΓSpecIso Γ(T, ⊤)).inv ≫ (W.hom ≫ T.toSpecΓ).appTop
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Hom.comp_appTop,
    Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
  erw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ]
  exact CommRingCat.hom_ext (RingHom.ext g.commutes)

/-- Maps to the affine base change are exactly algebra maps to global sections over `T`. -/
def points (W : Over T) : (W ⟶ schemeOver T A) ≃ AlgebraPoint T A W where
  toFun := point T A
  invFun := liftPoint T A
  left_inv g := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = first T A g
      rw [pullback.lift_fst]
      apply ext_to_Spec
      exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv ((Scheme.ΓSpecIso (.of A)).inv ≫
        (first T A g).appTop)
    · exact (pullback.lift_snd ..).trans (Over.w g).symm
  right_inv g := by
    let alg := algebraOn T W
    apply AlgHom.toRingHom_injective
    change ((Scheme.ΓSpecIso (.of A)).inv ≫ (first T A (liftPoint T A g)).appTop).hom = g.toRingHom
    unfold first liftPoint
    erw [pullback.lift_fst, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom g.toRingHom)]
    rfl

/-- Algebra coordinates of a test point commute with restriction. -/
lemma points_map {W V : Over T} (f : V ⟶ W) (k : W ⟶ schemeOver T A) (a : A) :
    points T A V (f ≫ k) a = f.left.appTop (points T A W k a) := by
  have h : first T A (f ≫ k) = f.left ≫ first T A k := Category.assoc ..
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ (first T A (f ≫ k)).appTop).hom a = _
  rw [h, Scheme.Hom.comp_appTop]
  rfl

end RelativeAffinePoints
end AlgebraicGeometry.RootStackArtin
