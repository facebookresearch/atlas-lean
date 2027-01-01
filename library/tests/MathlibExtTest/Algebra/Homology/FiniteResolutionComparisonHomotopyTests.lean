/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.FiniteResolutionComparisonHomotopy

/-!
# Examples for homotopies between augmented finite-resolution comparisons

These examples exercise augmented comparison maps, their homotopy-category images, and the
stated transport or projectivity hypotheses.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uP vP uQ vQ uA vA uB vB

open CategoryTheory CategoryTheory.Limits

namespace FiniteResolutionComparisonHomotopyClients

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {Q : Type uQ} [Category.{vQ} Q] [Preadditive Q]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable {i : P ⥤ A} [i.Additive] {j : Q ⥤ A} [j.Additive]
variable {X₁ X₂ X₃ : A}
variable {R₁ : Abelian.FiniteResolution i X₁} {R₂ : Abelian.FiniteResolution i X₂}
variable {R₃ : Abelian.FiniteResolution i X₃}
variable {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
variable (φ ψ : Abelian.FiniteResolution.Hom R₁ R₂ f)

section OriginalComparisons

variable [i.Full] [i.Faithful] (hproj : ∀ P₀ : P, Projective (i.obj P₀))

example : Homotopy φ.map ψ.map :=
  Abelian.FiniteResolution.comparisonHomotopy φ ψ hproj

example : Homotopy (Abelian.FiniteResolution.comparisonHom R₁ R₁ (𝟙 X₁) (fun n => hproj
  (R₁.complex.X n)) (fun n => hproj (R₁.complex.X n))).map
    (𝟙 R₁.complex) :=
  Abelian.FiniteResolution.comparisonHomotopyId R₁ hproj

example : Homotopy (Abelian.FiniteResolution.comparisonHom R₁ R₃ (f ≫ g) (fun n => hproj
  (R₁.complex.X n)) (fun n => hproj (R₃.complex.X n))).map
    ((Abelian.FiniteResolution.comparisonHom R₁ R₂ f (fun n => hproj (R₁.complex.X n)) (fun n =>
      hproj (R₂.complex.X n))).map ≫
      (Abelian.FiniteResolution.comparisonHom R₂ R₃ g (fun n => hproj (R₂.complex.X n)) (fun n =>
        hproj (R₃.complex.X n))).map) :=
  Abelian.FiniteResolution.comparisonHomotopyComp R₁ R₂ R₃ f g hproj

example : (HomotopyCategory.quotient P (ComplexShape.down ℕ)).map
      (Abelian.FiniteResolution.comparisonHom R₁ R₁ (𝟙 X₁) (fun n => hproj (R₁.complex.X n)) (fun n
        => hproj (R₁.complex.X n))).map =
    𝟙 ((HomotopyCategory.quotient P (ComplexShape.down ℕ)).obj R₁.complex) :=
  Abelian.FiniteResolution.comparisonHom_quotient_id R₁ hproj

end OriginalComparisons

section SourceChange

variable (F : P ⥤ Q) [F.Additive] (e : F ⋙ j ≅ i)

example (h : Homotopy φ.map ψ.map) (n m : ℕ) :
    (Abelian.FiniteResolution.Hom.mapSourceHomotopy F e φ ψ h).hom n m =
      F.map (h.hom n m) :=
  Abelian.FiniteResolution.Hom.mapSourceHomotopy_hom F e φ ψ h n m

example [j.Full] [j.Faithful]
    (χ : Abelian.FiniteResolution.Hom (R₁.mapSource F e) (R₂.mapSource F e) f)
    (h₁ : ∀ n : ℕ, Projective (i.obj (R₁.complex.X n)))
    (h₂ : ∀ n : ℕ, Projective (i.obj (R₂.complex.X n))) :
    Homotopy (φ.mapSource F e).map χ.map :=
  Abelian.FiniteResolution.sourceComparisonHomotopy F e φ χ h₁ h₂

example [i.Full] [i.Faithful] [j.Full] [j.Faithful]
    (hprojP : ∀ P₀ : P, Projective (i.obj P₀))
    (hprojQ : ∀ Q₀ : Q, Projective (j.obj Q₀)) :
    Homotopy ((Abelian.FiniteResolution.comparisonHom R₁ R₂ f (fun n => hprojP (R₁.complex.X n))
      (fun n => hprojP (R₂.complex.X n))).mapSource F e).map
      (Abelian.FiniteResolution.comparisonHom (R₁.mapSource F e) (R₂.mapSource F e) f (fun n =>
        hprojQ ((R₁.mapSource F e).complex.X n)) (fun n => hprojQ ((R₂.mapSource F e).complex.X
        n))).map :=
  Abelian.FiniteResolution.comparisonHomotopySourceChange F e R₁ R₂ f hprojP hprojQ

end SourceChange

section TargetChange

variable {k : P ⥤ B} [k.Additive]
variable (H : A ⥤ B) [H.Additive] [H.PreservesHomology] (e : i ⋙ H ≅ k)

example (h : Homotopy φ.map ψ.map) (n m : ℕ) :
    (Abelian.FiniteResolution.Hom.mapTargetHomotopy H e φ ψ h).hom n m = h.hom n m :=
  Abelian.FiniteResolution.Hom.mapTargetHomotopy_hom H e φ ψ h n m

example [k.Full] [k.Faithful]
    (χ : Abelian.FiniteResolution.Hom (R₁.mapTarget H e) (R₂.mapTarget H e) (H.map f))
    (h₁ : ∀ n : ℕ, Projective (k.obj (R₁.complex.X n)))
    (h₂ : ∀ n : ℕ, Projective (k.obj (R₂.complex.X n))) :
    Homotopy (φ.mapTarget H e).map χ.map :=
  Abelian.FiniteResolution.targetComparisonHomotopy H e φ χ h₁ h₂

example [i.Full] [i.Faithful] [k.Full] [k.Faithful]
    (hprojA : ∀ P₀ : P, Projective (i.obj P₀))
    (hprojB : ∀ P₀ : P, Projective (k.obj P₀)) :
    Homotopy ((Abelian.FiniteResolution.comparisonHom R₁ R₂ f (fun n => hprojA (R₁.complex.X n))
      (fun n => hprojA (R₂.complex.X n))).mapTarget H e).map
      (Abelian.FiniteResolution.comparisonHom (R₁.mapTarget H e) (R₂.mapTarget H e) (H.map f) (fun n
        => hprojB ((R₁.mapTarget H e).complex.X n)) (fun n => hprojB ((R₂.mapTarget H e).complex.X
        n))).map :=
  Abelian.FiniteResolution.comparisonHomotopyTargetChange H e R₁ R₂ f hprojA hprojB

end TargetChange

end FiniteResolutionComparisonHomotopyClients

end
