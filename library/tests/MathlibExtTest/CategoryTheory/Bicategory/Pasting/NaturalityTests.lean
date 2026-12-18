/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
Contributor: Avocado
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
/-!
# Two-factor naturality tests

Compile-time consumers pinning exact source and target types.
-/

namespace CategoryTheory.Bicategory.NaturalityTests

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
variable {o₀ o₁ o₂ o₃ o₄ o₅ : B}
variable (X : o₀ ⟶ o₁) (A' C' : o₁ ⟶ o₃) (A C : o₀ ⟶ o₂) (Y : o₂ ⟶ o₃)
variable (B' D' : o₃ ⟶ o₅) (B₀ D₀ : o₂ ⟶ o₄) (Z : o₄ ⟶ o₅)
variable (i : A ≅ C) (i' : A' ≅ C') (j : B₀ ≅ D₀) (j' : B' ≅ D')
variable (nA : X ≫ A' ≅ A ≫ Y) (mA : X ≫ C' ≅ C ≫ Y)
variable (nB : Y ≫ B' ≅ B₀ ≫ Z) (mB : Y ≫ D' ≅ D₀ ≫ Z)
variable (hA : nA.hom ≫ (i.hom ▷ Y) = (X ◁ i'.hom) ≫ mA.hom)
variable (hB : nB.hom ≫ (j.hom ▷ Z) = (Y ◁ j'.hom) ≫ mB.hom)

#check (twoFactorNaturalityIso nA nB :
  X ≫ (A' ≫ B') ≅ (A ≫ B₀) ≫ Z)

#check (twoFactorComparisonIso i j :
  A ≫ B₀ ≅ C ≫ D₀)

#check (twoFactorNaturalityIso_congr i i' j j' nA mA nB mB hA hB :
  (twoFactorNaturalityIso nA nB).hom ≫ ((twoFactorComparisonIso i j).hom ▷ Z) =
    (X ◁ (twoFactorComparisonIso i' j').hom) ≫ (twoFactorNaturalityIso mA mB).hom)

section Hom

variable (i₀ : A ⟶ C) (i₀' : A' ⟶ C') (j₀ : B₀ ⟶ D₀) (j₀' : B' ⟶ D')
variable (hA₀ : nA.hom ≫ (i₀ ▷ Y) = (X ◁ i₀') ≫ mA.hom)
variable (hB₀ : nB.hom ≫ (j₀ ▷ Z) = (Y ◁ j₀') ≫ mB.hom)

#check (twoFactorComparisonHom i₀ j₀ :
  A ≫ B₀ ⟶ C ≫ D₀)

#check (twoFactorNaturalityIso_hom_congr i₀ i₀' j₀ j₀' nA mA nB mB hA₀ hB₀ :
  (twoFactorNaturalityIso nA nB).hom ≫ (twoFactorComparisonHom i₀ j₀ ▷ Z) =
    (X ◁ twoFactorComparisonHom i₀' j₀') ≫ (twoFactorNaturalityIso mA mB).hom)

end Hom

section WhiskerContextComp

variable (R : o₀ ⟶ o₁) {f₀ f₁ f₂ : o₁ ⟶ o₂}
variable (s : f₀ ⟶ f₁) (t : f₁ ⟶ f₂) (tail : o₂ ⟶ o₃)

example : R ◁ ((s ≫ t) ▷ tail) =
    (R ◁ (s ▷ tail)) ≫ (R ◁ (t ▷ tail)) :=
  whiskerLeft_comp_whiskerRight R s t tail

#print axioms CategoryTheory.Bicategory.whiskerLeft_comp_whiskerRight

end WhiskerContextComp

section ComparisonVcomp

variable {A₀ A₁ A₂ : o₀ ⟶ o₂} {B₀ B₁ B₂ : o₂ ⟶ o₄}
variable (i₁ : A₀ ⟶ A₁) (i₂ : A₁ ⟶ A₂)
variable (j₁ : B₀ ⟶ B₁) (j₂ : B₁ ⟶ B₂)

example :
    twoFactorComparisonHom i₁ j₁ ≫ twoFactorComparisonHom i₂ j₂ =
      twoFactorComparisonHom (i₁ ≫ i₂) (j₁ ≫ j₂) :=
  twoFactorComparisonHom_vcomp i₁ i₂ j₁ j₂

#print axioms CategoryTheory.Bicategory.twoFactorComparisonHom_vcomp

end ComparisonVcomp

section ComparisonCancel

variable {A₀ A₁ A₂ : o₀ ⟶ o₂} {B₀ B₁ B₂ : o₂ ⟶ o₄}
variable (iC : A₀ ⟶ A₁) (jC : B₀ ≅ B₁)
variable (iIso : A₀ ≅ A₁) (jIso : B₀ ≅ B₁)
variable (pC : A₁ ⟶ A₂) (qC : B₁ ⟶ B₂)

example :
    (twoFactorComparisonIso iIso jIso).inv ≫
        twoFactorComparisonHom (iIso.hom ≫ pC) (jIso.hom ≫ qC) =
      twoFactorComparisonHom pC qC :=
  twoFactorComparisonIso_inv_comp_hom_vcomp iIso jIso pC qC

#print axioms CategoryTheory.Bicategory.twoFactorComparisonIso_inv_comp_hom_vcomp

example :
    (twoFactorComparisonIso (Iso.refl A₀) jC).inv ≫
        twoFactorComparisonHom iC jC.hom =
      iC ▷ B₁ :=
  twoFactorComparisonIso_inv_comp_hom iC jC

#print axioms CategoryTheory.Bicategory.twoFactorComparisonIso_inv_comp_hom

end ComparisonCancel

section Source

variable (X'' : o₀ ⟶ o₁) (Y'' : o₂ ⟶ o₃)
variable (k : X'' ≅ X) (jY : Y'' ≅ Y)
variable (sA : X ≫ A' ≅ A ≫ Y) (tA : X'' ≫ A' ≅ A ≫ Y'')
variable (sB : Y ≫ B' ≅ B₀ ≫ Z) (tB : Y'' ≫ B' ≅ B₀ ≫ Z)
variable (hsA : (k.hom ▷ A') ≫ sA.hom = tA.hom ≫ (A ◁ jY.hom))
variable (hsB : (jY.hom ▷ B') ≫ sB.hom = tB.hom)

#check (twoFactorNaturalityIso_congr_source k jY sA tA sB tB hsA hsB :
  (whiskerRightIso k (A' ≫ B') ≪≫ twoFactorNaturalityIso sA sB).hom =
    (twoFactorNaturalityIso tA tB).hom)

end Source

section Vertical

variable {XV XV' : o₀ ⟶ o₁} {YV YV' : o₂ ⟶ o₃} {ZV ZV' : o₄ ⟶ o₅}
variable (kX : XV ≅ XV') (kY : YV ≅ YV') (kZ : ZV ≅ ZV')
variable (vA : XV ≫ A' ≅ A ≫ YV) (vA' : XV' ≫ A' ≅ A ≫ YV')
variable (vB : YV ≫ B' ≅ B₀ ≫ ZV) (vB' : YV' ≫ B' ≅ B₀ ≫ ZV')
variable (hvA : (kX.hom ▷ A') ≫ vA'.hom = vA.hom ≫ (A ◁ kY.hom))
variable (hvB : (kY.hom ▷ B') ≫ vB'.hom = vB.hom ≫ (B₀ ◁ kZ.hom))

example : (whiskerRightIso kX (A' ≫ B')).hom ≫
      (twoFactorNaturalityIso vA' vB').hom =
    (twoFactorNaturalityIso vA vB).hom ≫
      (whiskerLeftIso (A ≫ B₀) kZ).hom :=
  twoFactorNaturalityIso_vertical_congr kX kY kZ vA vA' vB vB' hvA hvB

#print axioms CategoryTheory.Bicategory.twoFactorNaturalityIso_vertical_congr

end Vertical

section Assoc

variable {o₆ o₇ : B}
variable {X₀ : o₀ ⟶ o₁} {A₁ : o₁ ⟶ o₃} {A₀ : o₀ ⟶ o₂} {X₁ : o₂ ⟶ o₃}
variable {B₁ : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄} {X₂ : o₄ ⟶ o₅}
variable {C₁ : o₅ ⟶ o₇} {C₀ : o₄ ⟶ o₆} {X₃ : o₆ ⟶ o₇}
variable (aA : X₀ ≫ A₁ ≅ A₀ ≫ X₁) (aB : X₁ ≫ B₁ ≅ B₀ ≫ X₂)
  (aC : X₂ ≫ C₁ ≅ C₀ ≫ X₃)

#check (twoFactorNaturalityIso_assoc aA aB aC :
  (twoFactorNaturalityIso aA (twoFactorNaturalityIso aB aC)).hom ≫
      ((α_ A₀ B₀ C₀).inv ▷ X₃) =
    (X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫
      (twoFactorNaturalityIso (twoFactorNaturalityIso aA aB) aC).hom)

example : (twoFactorNaturalityIso aA (twoFactorNaturalityIso aB aC)).hom ≫
      ((α_ A₀ B₀ C₀).inv ▷ X₃) =
    (X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫
      (twoFactorNaturalityIso (twoFactorNaturalityIso aA aB) aC).hom :=
  twoFactorNaturalityIso_assoc aA aB aC

#print axioms CategoryTheory.Bicategory.twoFactorNaturalityIso_assoc

end Assoc

#print axioms twoFactorNaturalityIso
#print axioms twoFactorComparisonIso
#print axioms twoFactorComparisonHom
#print axioms twoFactorNaturalityIso_congr
#print axioms twoFactorNaturalityIso_hom_congr
#print axioms twoFactorNaturalityIso_congr_source

end CategoryTheory.Bicategory.NaturalityTests

namespace CategoryTheory.Bicategory.PseudofunctorNaturalityTests

open CategoryTheory Bicategory CategoryTheory.Pseudofunctor

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable (H : Pseudofunctor B C)

#check CategoryTheory.Pseudofunctor.mapSquare
#check CategoryTheory.Pseudofunctor.map_threeFactorNaturalityIso
#check CategoryTheory.Pseudofunctor.mapSquare_hom_congr
#check CategoryTheory.Pseudofunctor.mapSquare_comp

variable {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : B}
variable {X : x₀ ⟶ y₀} {p : x₀ ⟶ x₁} {p' : y₀ ⟶ y₁}
variable {Y : x₁ ⟶ y₁} {q : x₁ ⟶ x₂} {q' : y₁ ⟶ y₂}
variable {Z : x₂ ⟶ y₂} {r : x₂ ⟶ x₃} {r' : y₂ ⟶ y₃}
variable {W : x₃ ⟶ y₃}
variable (n₁ : X ≫ p' ≅ p ≫ Y) (n₂ : Y ≫ q' ≅ q ≫ Z)
  (n₃ : Z ≫ r' ≅ r ≫ W)

example :
    let n := Bicategory.twoFactorNaturalityIso n₁
      (Bicategory.twoFactorNaturalityIso n₂ n₃)
    let split := H.mapComp p (q ≫ r) ≪≫
      whiskerLeftIso (H.map p) (H.mapComp q r)
    let split' := H.mapComp p' (q' ≫ r') ≪≫
      whiskerLeftIso (H.map p') (H.mapComp q' r')
    (H.mapSquare n).hom ≫ (split.hom ▷ H.map W) =
      (H.map X ◁ split'.hom) ≫
        (Bicategory.twoFactorNaturalityIso (H.mapSquare n₁)
          (Bicategory.twoFactorNaturalityIso
            (H.mapSquare n₂) (H.mapSquare n₃))).hom :=
  H.map_threeFactorNaturalityIso n₁ n₂ n₃

section MapSquareComp

universe w₃ v₃ u₃

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]
variable (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
variable {x y z w : B} {p₀ : x ⟶ y} {q₀ : y ⟶ w}
  {p₁ : x ⟶ z} {q₁ : z ⟶ w}
variable (s : p₀ ≫ q₀ ≅ p₁ ≫ q₁)

example : (F.comp G).mapSquare s = G.mapSquare (F.mapSquare s) :=
  F.mapSquare_comp G s

#print axioms CategoryTheory.Pseudofunctor.mapSquare_comp

end MapSquareComp

section MapSquareHomCongr

variable {a b c d : B} {X₀ : a ⟶ b} {Y₀ : c ⟶ d}
variable {A₀ B₀ : a ⟶ c} {A₁ B₁ : b ⟶ d}
variable (sA : X₀ ≫ A₁ ≅ A₀ ≫ Y₀) (sB : X₀ ≫ B₁ ≅ B₀ ≫ Y₀)
variable (k₀ : A₀ ≅ B₀) (k₁ : A₁ ≅ B₁)
variable (hk : sA.hom ≫ (k₀.hom ▷ Y₀) = (X₀ ◁ k₁.hom) ≫ sB.hom)

example : (H.mapSquare sA).hom ≫ ((H.map₂Iso k₀).hom ▷ H.map Y₀) =
    (H.map X₀ ◁ (H.map₂Iso k₁).hom) ≫ (H.mapSquare sB).hom :=
  H.mapSquare_hom_congr sA sB k₀ k₁ hk

#print axioms CategoryTheory.Pseudofunctor.mapSquare_hom_congr

end MapSquareHomCongr

section MapSquareFourCorner

variable {a₀ a₁ b₀ b₁ : B}
variable {X₀ X₁ : a₀ ⟶ a₁} {A₁ B₁ : a₁ ⟶ b₁}
variable {A₀ B₀ : a₀ ⟶ b₀} {Y₀ Y₁ : b₀ ⟶ b₁}
variable (qA : X₀ ≫ A₁ ≅ A₀ ≫ Y₀) (qB : X₁ ≫ B₁ ≅ B₀ ≫ Y₁)
variable (iX : X₀ ≅ X₁) (iA₁ : A₁ ≅ B₁)
variable (iA₀ : A₀ ≅ B₀) (iY : Y₀ ≅ Y₁)
variable (hq : qA.hom ≫ (twoFactorComparisonIso iA₀ iY).hom =
  (twoFactorComparisonIso iX iA₁).hom ≫ qB.hom)

example : (H.mapSquare qA).hom ≫
      (twoFactorComparisonIso (H.map₂Iso iA₀) (H.map₂Iso iY)).hom =
    (twoFactorComparisonIso (H.map₂Iso iX) (H.map₂Iso iA₁)).hom ≫
      (H.mapSquare qB).hom :=
  H.mapSquare_fourCorner_congr qA qB iX iA₁ iA₀ iY hq

#print axioms CategoryTheory.Pseudofunctor.mapSquare_fourCorner_congr

end MapSquareFourCorner

#print axioms CategoryTheory.Pseudofunctor.mapSquare
#print axioms CategoryTheory.Pseudofunctor.map_threeFactorNaturalityIso

end CategoryTheory.Bicategory.PseudofunctorNaturalityTests
