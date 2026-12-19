/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequence
public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorKernelChain
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotients governing composition of filtered linear maps

Let f and g preserve F, G and H. Write S = f⁻¹(G), T = (g ∘ f)⁻¹(H),
D₁ = F + ker f and D₂ = F + ker(g ∘ f). The composition sequence compares
S/D₁ and T/D₂ through S/(S ∩ D₂) and (S + D₂)/D₂. Its final quotient is
T/(S + D₂). Compatibility identifies S + D₂ with S + ker(g ∘ f).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)


/-- The two composition denominators are nested. -/
theorem filteredCompositionDenominator_le : F ⊔ f.ker ≤ F ⊔ (g.comp f).ker :=
  sup_le_sup_left (f.ker_le_ker_comp g) F

/-- Preservation of G and H nests their preimages in M. -/
theorem filteredCompositionPreimage_le (hG : G ≤ H.comap g) :
    G.comap f ≤ H.comap (g.comp f) := by
  intro x hx
  exact hG hx

/-- Compatibility of the first map places its source filtration in the composite preimage. -/
theorem filteredCompositionSource_le (hF : F ≤ G.comap f) (hG : G ≤ H.comap g) :
    F ≤ H.comap (g.comp f) :=
  hF.trans (f.filteredCompositionPreimage_le g G H hG)

/-- The composite denominator lies in the composite preimage. -/
theorem filteredCompositionDenominator_le_preimage
    (hF : F ≤ G.comap f) (hG : G ≤ H.comap g) :
    F ⊔ (g.comp f).ker ≤ H.comap (g.comp f) :=
  (g.comp f).sup_ker_le_preimage F H (f.filteredCompositionSource_le g F G H hF hG)

/-- The larger image denominator lies in the composite preimage. -/
theorem filteredCompositionImage_le_preimage
    (hF : F ≤ G.comap f) (hG : G ≤ H.comap g) :
    G.comap f ⊔ (F ⊔ (g.comp f).ker) ≤ H.comap (g.comp f) :=
  sup_le (f.filteredCompositionPreimage_le g G H hG)
    (f.filteredCompositionDenominator_le_preimage g F G H hF hG)

/-- Compatibility removes F from the larger image denominator. -/
theorem filteredCompositionImage_eq (hF : F ≤ G.comap f) :
    G.comap f ⊔ (F ⊔ (g.comp f).ker) = G.comap f ⊔ (g.comp f).ker := by
  rw [← sup_assoc, sup_eq_left.mpr hF]

/-- The part of D₂ meeting S, modulo D₁, contributes to the kernel of the comparison map. -/
abbrev CompositionKernelContribution :=
  ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype) ⧸
    ((F ⊔ f.ker).comap (G.comap f).subtype).comap
      ((F ⊔ (g.comp f).ker).comap (G.comap f).subtype).subtype

/-- The quotient S/(S ∩ D₂) is the image presentation used in the composition sequence. -/
abbrev CompositionImageQuotient :=
  (G.comap f) ⧸ (F ⊔ (g.comp f).ker).comap (G.comap f).subtype

/-- The image cell is (S + D₂)/D₂, with the denominator restricted to S + D₂. -/
abbrev CompositionImageCell :=
  (G.comap f ⊔ (F ⊔ (g.comp f).ker)) ⧸
    (F ⊔ (g.comp f).ker).comap (G.comap f ⊔ (F ⊔ (g.comp f).ker)).subtype

/-- The residual quotient measures which composite preimages fail to lift through S modulo D₂. -/
abbrev CompositionResidual :=
  (H.comap (g.comp f)) ⧸
    (G.comap f ⊔ (F ⊔ (g.comp f).ker)).comap (H.comap (g.comp f)).subtype

/-- The structural source square compares f with g ∘ f using identity on M and g on N. -/
def compositionStrictnessSquare (hG : G ≤ H.comap g) :
    StrictnessSquare f F G (g.comp f) F H where
  source := LinearMap.id
  target := g
  comm := by ext x; rfl
  map_source := by intro x hx; exact hx
  map_target := hG

/-- The composition comparison sends a preimage class to the same class for g ∘ f. -/
def compositionObstructionMap (hG : G ≤ H.comap g) :
    f.StrictnessObstruction F G →ₗ[R] (g.comp f).StrictnessObstruction F H :=
  (f.compositionStrictnessSquare g F G H hG).obstructionMap

/-- The comparison map preserves representatives in M. -/
theorem compositionObstructionMap_mk (hG : G ≤ H.comap g) (x : G.comap f) :
    f.compositionObstructionMap g F G H hG (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (⟨(x : M), f.filteredCompositionPreimage_le g G H hG x.property⟩ :
          H.comap (g.comp f)) := rfl

/-- The composite preimage projects onto the residual quotient. -/
def compositionResidualProjection :
    (g.comp f).StrictnessObstruction F H →ₗ[R] f.CompositionResidual g F G H :=
  Submodule.factor (Submodule.comap_mono (le_sup_right :
    F ⊔ (g.comp f).ker ≤ G.comap f ⊔ (F ⊔ (g.comp f).ker)))

/-- The residual projection sends a composite preimage to its larger-denominator class. -/
theorem compositionResidualProjection_mk (x : H.comap (g.comp f)) :
    f.compositionResidualProjection g F G H (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x : f.CompositionResidual g F G H) :=
  Submodule.factor_mk _ x

/-- Every residual class has a composite-obstruction preimage. -/
theorem compositionResidualProjection_surjective :
    Function.Surjective (f.compositionResidualProjection g F G H) :=
  Submodule.factor_surjective _

/-- The residual projection kills the comparison image. -/
theorem compositionObstructionMap_residualProjection (hG : G ≤ H.comap g) :
    (f.compositionResidualProjection g F G H).comp
      (f.compositionObstructionMap g F G H hG) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    ((F ⊔ f.ker).comap (G.comap f).subtype).mkQ_surjective x
  rw [LinearMap.comp_apply, f.compositionObstructionMap_mk,
    f.compositionResidualProjection_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (le_sup_left : G.comap f ≤ G.comap f ⊔ (F ⊔ (g.comp f).ker)) y.property

end LinearMap
