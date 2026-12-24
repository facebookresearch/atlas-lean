/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.Twist

/-!
# Interchanging the two factors of the relative Frobenius product

Let `U` be a scheme over `𝔽_p` for a prime `p` and `X` a scheme over `U`. Write `X⁽ᵖ⁾` for
its pullback along the absolute Frobenius of `U`, and `F : X ⟶ X⁽ᵖ⁾` for relative Frobenius.
For any `U`-map `V : X⁽ᵖ⁾ ⟶ X`, the endomorphism `F ∘ V` of `X⁽ᵖ⁾` is the Frobenius-base
pullback of `V ∘ F`.
-/

public noncomputable section

namespace MathlibExt.CartierFV

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FrobeniusGeometry PDivisibleBaseChangeModels
open PDivisibleCartierFrobeniusVerschiebung

variable (p : ℕ) [Fact p.Prime] (U : Over (Spec (.of (ZMod p))))

private theorem factors {C : Type*} [Category C] {X Y S : C} (q : Y ⟶ X) (s : Y ⟶ S)
    (x : X ⟶ S) (g : S ⟶ S) (F : X ⟶ Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (h₁ : F ≫ q = a) (h₂ : F ≫ s = x) (hq : b ≫ q = q ≫ a)
    (hs : b ≫ s = s ≫ g) (w : q ≫ x = s ≫ g) :
    (q ≫ F) ≫ q = b ≫ q ∧ (q ≫ F) ≫ s = b ≫ s := by
  rw [Category.assoc, Category.assoc, h₁, h₂, hq, hs, w]
  exact ⟨rfl, rfl⟩

/-- Projection to the original level followed by relative Frobenius equals the absolute
Frobenius of the pullback scheme. -/
theorem projection_relative (X : Over U.left) :
    let Y := (Over.pullback (frobeniusBase p U)).obj X
    pullback.fst X.hom (frobeniusBase p U) ≫ ((relativeNat p U).app X).left =
      absoluteFrobenius Y.left p (isInCharacteristic_of_over ((Over.map U.hom).obj Y)) := by
  let Y := (Over.pullback (frobeniusBase p U)).obj X
  let q := pullback.fst X.hom (frobeniusBase p U)
  let s := Y.hom
  let hY := isInCharacteristic_of_over ((Over.map U.hom).obj Y)
  let hX := isInCharacteristic_of_over ((Over.map U.hom).obj X)
  have e := factors q s X.hom (frobeniusBase p U) ((relativeNat p U).app X).left
    (absoluteFrobenius X.left p hX) (absoluteFrobenius Y.left p hY) (relativeNat_fst p U X)
    (Over.w ((relativeNat p U).app X)) (absoluteFrobenius_naturality p hY hX q)
    (absoluteFrobenius_naturality p hY (isInCharacteristic_of_over U) s) pullback.condition
  exact pullback.hom_ext e.1 e.2

/-- Reversing a composite with relative Frobenius pulls the composite back to the twist. -/
theorem reverse_relative (X : Over U.left) (V : (Over.pullback (frobeniusBase p U)).obj X ⟶ X) :
    V ≫ (relativeNat p U).app X =
      (Over.pullback (frobeniusBase p U)).map ((relativeNat p U).app X ≫ V) := by
  let s := frobeniusBase p U
  let Y := (Over.pullback s).obj X
  let q := pullback.fst X.hom s
  let F := (relativeNat p U).app X
  let a := absoluteFrobenius Y.left p (isInCharacteristic_of_over ((Over.map U.hom).obj Y))
  let b := absoluteFrobenius X.left p (isInCharacteristic_of_over ((Over.map U.hom).obj X))
  have hq : (V ≫ F).left ≫ q = ((Over.pullback s).map (F ≫ V)).left ≫ q := by
    calc
      _ = V.left ≫ b := (Category.assoc _ _ _).trans (congrArg (V.left ≫ ·) (relativeNat_fst p U X))
      _ = a ≫ V.left := (absoluteFrobenius_naturality p _ _ V.left).symm
      _ = (q ≫ F.left) ≫ V.left := congrArg (· ≫ V.left) (projection_relative p U X).symm
      _ = q ≫ (F ≫ V).left := Category.assoc _ _ _
      _ = _ := (pullback.lift_fst _ _ _).symm
  exact Over.OverMorphism.ext (pullback.hom_ext hq ((Over.w (V ≫ F)).trans
    (Over.w ((Over.pullback s).map (F ≫ V))).symm))

end MathlibExt.CartierFV
