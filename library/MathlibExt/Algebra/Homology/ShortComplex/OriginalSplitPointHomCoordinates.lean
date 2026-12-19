/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointKernelQuotient

/-!
# Endpoint coordinates for split-row points

The maps c(x)=(x⋆r,x⋆g) and j(a,b)=a⋆f+b⋆σ are additive and inverse. Their formulas agree
with the canonical splitting isomorphism θ : S₂ ≅ S₁ ⊞ S₃.

Let C be preadditive with a zero object, S₁ → S₂ → S₃ a short complex with splitting s, and P
a source object. Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. The symbol x⋆y denotes diagrammatic composition (first x, then y),
matching Lean `x ≫ y`. Put G_{s,P}(x)=x⋆g and Q_s(P)=Hom(P,S₂)/ker G_{s,P}, with class [x]
and endpoint reader ε_{s,P}([x])=x⋆g. This is an endpoint Hom quotient; the homology of the
split row is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

/-- The middle point has retraction and last-endpoint Hom coordinates.

\(c_{s,P}(x)=(x\star r,x\star g)\).

Source: derived here. -/
def originalPointCoordinates : (P ⟶ S.X₂) →+ (P ⟶ S.X₁) × (P ⟶ S.X₃) where
  toFun x := (x ≫ s.r, x ≫ S.g)
  map_zero' := by
    apply Prod.ext <;> exact Limits.zero_comp _
  map_add' x y := by
    apply Prod.ext <;> exact Preadditive.add_comp _ _ _ _ _ _

/-- The supplied inclusion and section reconstruct two point-Hom coordinates.

\(j_{s,P}(a,b)=a\star f+b\star\sigma\).

Source: derived here. -/
def originalPointReconstruction : (P ⟶ S.X₁) × (P ⟶ S.X₃) →+ (P ⟶ S.X₂) where
  toFun x := x.1 ≫ S.f + x.2 ≫ s.s
  map_zero' := by simp only [Limits.zero_comp, add_zero]
  map_add' x y := by
    simp only [Preadditive.add_comp]
    abel

/-- The reconstruction recovers every middle point from its coordinates.

\(j_{s,P}(c_{s,P}(x))=x\).

Source: derived here. -/
theorem originalPointReconstruction_coordinates (x : P ⟶ S.X₂) :
    originalPointReconstruction s P (originalPointCoordinates s P x) = x :=
  (originalPoint_fiber_decomposition s P x).symm

/-- The coordinates recover both endpoint points from their reconstruction.

\(c_{s,P}(j_{s,P}(a,b))=(a,b)\).

Source: derived here. -/
theorem originalPointCoordinates_reconstruction (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    originalPointCoordinates s P (originalPointReconstruction s P x) = x := by
  apply Prod.ext
  · change (x.1 ≫ S.f + x.2 ≫ s.s) ≫ s.r = x.1
    rw [Preadditive.add_comp, Category.assoc, s.f_r, Category.comp_id,
      Category.assoc, s.s_r, Limits.comp_zero, add_zero]
  · change (x.1 ≫ S.f + x.2 ≫ s.s) ≫ S.g = x.2
    rw [Preadditive.add_comp, Category.assoc, S.zero, Limits.comp_zero,
      Category.assoc, s.s_g, Category.comp_id, zero_add]

variable [HasBinaryBiproduct S.X₁ S.X₃]

/-- The point coordinates agree with the existing binary-biproduct splitting chart.

\(c_{s,P}(x)=(x\star\theta_s\star\pi_1,x\star\theta_s\star\pi_2)\).

Source: derived here. -/
theorem originalPointCoordinates_native_chart (x : P ⟶ S.X₂) :
    originalPointCoordinates s P x =
      (x ≫ (s.isoBinaryBiproduct).hom ≫ biprod.fst,
        x ≫ (s.isoBinaryBiproduct).hom ≫ biprod.snd) := by
  apply Prod.ext
  · change x ≫ s.r = x ≫ biprod.lift s.r S.g ≫ biprod.fst
    simp only [Category.assoc, biprod.lift_fst]
  · change x ≫ S.g = x ≫ biprod.lift s.r S.g ≫ biprod.snd
    simp only [Category.assoc, biprod.lift_snd]

/-- The endpoint reconstruction agrees with the existing split chart inverse.

\(j_{s,P}(a,b)=\langle a,b\rangle\star\theta_s^{-1}\).

Source: derived here. -/
theorem originalPointReconstruction_native_chart
    (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    originalPointReconstruction s P x =
      biprod.lift x.1 x.2 ≫ (s.isoBinaryBiproduct).inv := by
  change x.1 ≫ S.f + x.2 ≫ s.s =
    biprod.lift x.1 x.2 ≫ biprod.desc S.f s.s
  exact (biprod.lift_desc).symm

end CategoryTheory.ShortComplex.Splitting
