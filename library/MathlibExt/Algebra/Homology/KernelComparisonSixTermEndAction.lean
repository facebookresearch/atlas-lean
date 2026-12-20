/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermCoefficients
public import MathlibExt.Algebra.Homology.KernelComparisonBoundaryNaturality
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Endomorphism-ring actions on the complete comparison sequence

Endomorphisms of the second coefficient functor act on all six terms at once. The action is
additive and respects the reversed multiplication convention for categorical endomorphisms.
The signed connecting component and the quotient-kernel boundary chart respect this action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  {X Y : C} (f : X ⟶ Y)
  [PreservesColimit (parallelPair (kernelComparison f F) 0) G]

local notation "κ" => kernelComparison f F
local notation "a" => G.map κ
local notation "b" => kernelComparison (F.map f) G
local notation "c" => kernelComparison f (F ⋙ G)

/-- The zero coefficient transformation acts by the zero morphism on the complete sequence. -/
theorem kernelComparisonSixTermCoefficientMap_zero :
    F.kernelComparisonSixTermCoefficientMap G G 0 f = 0 := by
  ext i
  fin_cases i <;>
    simp [kernelComparisonSixTermCoefficientMap, kernel.map_zero, cokernel.map_zero]

/-- Coefficient addition acts additively on all three kernel and three cokernel terms. -/
theorem kernelComparisonSixTermCoefficientMap_add (η θ : G ⟶ G) :
    F.kernelComparisonSixTermCoefficientMap G G (η + θ) f =
      F.kernelComparisonSixTermCoefficientMap G G η f +
        F.kernelComparisonSixTermCoefficientMap G G θ f := by
  have hk :
      kernel.map (G.map (F.map f)) (G.map (F.map f))
          ((η + θ).app (F.obj X)) ((η + θ).app (F.obj Y))
          ((η + θ).naturality (F.map f)) =
        kernel.map (G.map (F.map f)) (G.map (F.map f))
            (η.app (F.obj X)) (η.app (F.obj Y)) (η.naturality (F.map f)) +
          kernel.map (G.map (F.map f)) (G.map (F.map f))
            (θ.app (F.obj X)) (θ.app (F.obj Y)) (θ.naturality (F.map f)) := by
    apply (cancel_mono (kernel.ι (G.map (F.map f)))).1
    simp only [kernel.map, kernel.lift_ι, NatTrans.add_app,
      Preadditive.add_comp, Preadditive.comp_add]
  ext i
  fin_cases i
  · apply (cancel_mono (kernel.ι a)).1
    simp only [kernelComparisonSixTermCoefficientMap, kernel.map, kernel.lift_ι,
      NatTrans.add_app, Preadditive.add_comp, Preadditive.comp_add]
  · apply (cancel_mono (kernel.ι c)).1
    simp only [kernelComparisonSixTermCoefficientMap, kernel.map, kernel.lift_ι,
      NatTrans.add_app, Preadditive.add_comp, Preadditive.comp_add]
  · apply (cancel_mono (kernel.ι b)).1
    simp only [kernelComparisonSixTermCoefficientMap, kernel.map, kernel.lift_ι,
      NatTrans.add_app, Preadditive.add_comp, Preadditive.comp_add]
  · rfl
  · apply (cancel_epi (cokernel.π c)).1
    simp only [kernelComparisonSixTermCoefficientMap, cokernel.map, cokernel.π_desc,
      hk, Preadditive.add_comp, Preadditive.comp_add]
  · apply (cancel_epi (cokernel.π b)).1
    simp only [kernelComparisonSixTermCoefficientMap, cokernel.map, cokernel.π_desc,
      hk, Preadditive.add_comp, Preadditive.comp_add]

/-- The coefficient endomorphism ring acts on the complete six-term sequence. -/
def kernelComparisonSixTermEndRingHom :
    End G →+* End (F.kernelComparisonSixTermSequence G f) where
  toFun r := End.of (F.kernelComparisonSixTermCoefficientMap G G r.asHom f)
  map_one' := by
    apply End.ext
    change F.kernelComparisonSixTermCoefficientMap G G (𝟙 G) f = 𝟙 _
    exact F.kernelComparisonSixTermCoefficientMap_id G f
  map_mul' r s := by
    apply End.ext
    change F.kernelComparisonSixTermCoefficientMap G G (s.asHom ≫ r.asHom) f =
      F.kernelComparisonSixTermCoefficientMap G G s.asHom f ≫
        F.kernelComparisonSixTermCoefficientMap G G r.asHom f
    exact F.kernelComparisonSixTermCoefficientMap_comp G G s.asHom f G r.asHom
  map_zero' := by
    apply End.ext
    change F.kernelComparisonSixTermCoefficientMap G G 0 f = 0
    exact F.kernelComparisonSixTermCoefficientMap_zero G f
  map_add' r s := by
    apply End.ext
    change F.kernelComparisonSixTermCoefficientMap G G (r.asHom + s.asHom) f = _
    exact F.kernelComparisonSixTermCoefficientMap_add G f r.asHom s.asHom

/-- The fourth term carries the coefficient action on the first-comparison cokernel. -/
theorem kernelComparisonSixTermEndRingHom_three (r : End G) :
    ((F.kernelComparisonSixTermEndRingHom G f r).asHom).app ⟨3, by decide⟩ =
      r.asHom.app (cokernel κ) := rfl

/-- The coefficient action commutes with the signed connecting morphism. -/
theorem kernelComparisonSixTermEndRingHom_connecting (r : End G) :
    F.kernelComparisonConnectingMap G f ≫ r.asHom.app (cokernel κ) =
      ((F.kernelComparisonSixTermEndRingHom G f r).asHom).app ⟨2, by decide⟩ ≫
        F.kernelComparisonConnectingMap G f :=
  F.kernelComparisonConnectingMap_coefficient_square G G r.asHom f

end CategoryTheory.Functor
