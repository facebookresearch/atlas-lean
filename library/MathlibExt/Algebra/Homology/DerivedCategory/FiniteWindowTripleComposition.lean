/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowComposition

/-!
# Three-stage finite-window composition

Three structural amplitudes add, and the actual cohomology comparison
uses [n-d₀-d₁-d₂,n-e₀-e₁-e₂]. The native functor associator identifies
the two parenthesizations and preserves their actual projection and
inclusion cospan. No comparison of derived models or convergence input
is added to the three actual triangulated functors.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD uE vE wE uA vA wA

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  (T : DerivedCategory C ⥤ DerivedCategory D) [T.CommShift ℤ] [T.IsTriangulated]
  (U : DerivedCategory D ⥤ DerivedCategory E) [U.CommShift ℤ] [U.IsTriangulated]
  (V : DerivedCategory E ⥤ DerivedCategory A) [V.CommShift ℤ] [V.IsTriangulated]
  (e₀ d₀ e₁ d₁ e₂ d₂ : ℤ) [StructuralAmplitude T e₀ d₀]
  [StructuralAmplitude U e₁ d₁] [StructuralAmplitude V e₂ d₂]
  (n : ℤ) (K : DerivedCategory C)

def tripleIso : (homologyFunctor A n).obj (V.obj (U.obj (T.obj K))) ≅
    (homologyFunctor A n).obj
      (V.obj (U.obj (T.obj ((window (n - d₀ - d₁ - d₂) (n - e₀ - e₁ - e₂)).obj K)))) :=
  comparisonIso ((T ⋙ U) ⋙ V) (e₀ + e₁ + e₂) (d₀ + d₁ + d₂) n
    (n - d₀ - d₁ - d₂) (n - e₀ - e₁ - e₂) (by omega) (by omega) K

/-- The three-stage comparison keeps the actual three composite images of the native maps. -/
@[reassoc]
theorem tripleIso_cospan : (tripleIso T U V e₀ d₀ e₁ d₁ e₂ d₂ n K).hom ≫
    (homologyFunctor A n).map (V.map (U.map (T.map
      ((TStructure.t.truncLEι (n - e₀ - e₁ - e₂)).app
        ((TStructure.t.truncGE (n - d₀ - d₁ - d₂)).obj K))))) =
      (homologyFunctor A n).map (V.map (U.map (T.map
        ((TStructure.t.truncGEπ (n - d₀ - d₁ - d₂)).app K)))) :=
  comparisonIso_cospan ((T ⋙ U) ⋙ V) (e₀ + e₁ + e₂) (d₀ + d₁ + d₂) n
    (n - d₀ - d₁ - d₂) (n - e₀ - e₁ - e₂) (by omega) (by omega) K

/-- The native associator transports the structural amplitude as well as the actual functor. -/
def tripleRightAmplitude : StructuralAmplitude (T ⋙ (U ⋙ V))
    (e₀ + e₁ + e₂) (d₀ + d₁ + d₂) := by
  simpa only [add_assoc] using
    (inferInstance : StructuralAmplitude (T ⋙ (U ⋙ V)) (e₀ + (e₁ + e₂)) (d₀ + (d₁ + d₂)))

/-- Parenthesization is identified by the actual functor associator, without a new output law. -/
theorem tripleIso_associator :
    letI := tripleRightAmplitude T U V e₀ d₀ e₁ d₁ e₂ d₂
    (homologyFunctor A n).map ((Functor.associator T U V).hom.app K) ≫
        (comparisonIso (T ⋙ (U ⋙ V)) (e₀ + e₁ + e₂) (d₀ + d₁ + d₂) n
          (n - d₀ - d₁ - d₂) (n - e₀ - e₁ - e₂) (by omega) (by omega) K).hom =
      (tripleIso T U V e₀ d₀ e₁ d₁ e₂ d₂ n K).hom ≫
        (homologyFunctor A n).map ((Functor.associator T U V).hom.app
          ((window (n - d₀ - d₁ - d₂) (n - e₀ - e₁ - e₂)).obj K)) := by
  letI := tripleRightAmplitude T U V e₀ d₀ e₁ d₁ e₂ d₂
  exact comparisonIso_transformation ((T ⋙ U) ⋙ V) (T ⋙ (U ⋙ V))
    (e₀ + e₁ + e₂) (d₀ + d₁ + d₂) (e₀ + e₁ + e₂) (d₀ + d₁ + d₂) n
    (n - d₀ - d₁ - d₂) (n - e₀ - e₁ - e₂)
    (by omega) (by omega) (by omega) (by omega) (Functor.associator T U V).hom K

end DerivedCategory.FiniteWindow
