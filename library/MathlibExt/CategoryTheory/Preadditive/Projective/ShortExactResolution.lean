/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import MathlibExt.Algebra.Homology.HomologySequenceMiddle

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (S : ShortComplex (ChainComplex C ℕ)) (T : ShortComplex C)
  (hS : S.ShortExact) (hT : T.ShortExact)
  (φ : S ⟶ T.map (ChainComplex.single₀ C))
  (h₁ : ∀ q : ℕ, Projective (S.X₁.X q))
  (h₃ : ∀ q : ℕ, Projective (S.X₃.X q))
  (hπ₁ : _root_.QuasiIso (K := S.X₁)
    (L := (ChainComplex.single₀ C).obj T.X₁) φ.τ₁)
  (hπ₃ : _root_.QuasiIso (K := S.X₃)
    (L := (ChainComplex.single₀ C).obj T.X₃) φ.τ₃)

/-- Construct the middle projective resolution in an augmented short-exact
diagram of nonnegative chain complexes. The outer terms are projective and the
two outer augmentations are quasi-isomorphisms. Degreewise splitting gives
projective middle terms, and the homology sequence gives the middle
quasi-isomorphism. -/
noncomputable def projectiveResolutionOfAugmentedShortExact :
    ProjectiveResolution T.X₂ where
  complex := S.X₂
  projective := fun q => by
    have hq : (S.map (HomologicalComplex.eval C (ComplexShape.down ℕ) q)).ShortExact :=
      hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.down ℕ) q)
    let : Projective
        ((S.map (HomologicalComplex.eval C (ComplexShape.down ℕ) q)).X₁) := by
      change Projective (S.X₁.X q)
      exact h₁ q
    let : Projective
        ((S.map (HomologicalComplex.eval C (ComplexShape.down ℕ) q)).X₃) := by
      change Projective (S.X₃.X q)
      exact h₃ q
    change Projective
      ((S.map (HomologicalComplex.eval C (ComplexShape.down ℕ) q)).X₂)
    exact Projective.of_iso ((hq.splittingOfProjective).isoBinaryBiproduct).symm
      (by infer_instance)
  hasHomology := fun _ => by infer_instance
  π := φ.τ₂
  quasiIso := HomologicalComplex.HomologySequence.quasiIso_τ₂ φ hS
    (hT.map_of_exact (ChainComplex.single₀ C)) hπ₁ hπ₃

/-- The constructed resolution has the middle chain complex.
-/
@[simp]
lemma projectiveResolutionOfAugmentedShortExact_complex :
    (projectiveResolutionOfAugmentedShortExact S T hS hT φ h₁ h₃ hπ₁ hπ₃).complex =
      S.X₂ := rfl

/-- The constructed resolution uses the middle augmentation.
-/
@[simp]
lemma projectiveResolutionOfAugmentedShortExact_π :
    (projectiveResolutionOfAugmentedShortExact S T hS hT φ h₁ h₃ hπ₁ hπ₃).π =
      φ.τ₂ := rfl

end CategoryTheory.ShortComplex
