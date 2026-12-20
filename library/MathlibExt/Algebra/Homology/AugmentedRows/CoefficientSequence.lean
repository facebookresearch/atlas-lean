/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.ShortExactSequence
public import MathlibExt.Algebra.Homology.AugmentedRows.CoefficientChainIso
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The augmentation sequence under additive coefficients

Each degree of the augmentation sequence is split. An additive
coefficient functor maps these splittings, so its image sequence remains
degreewise split and is short exact whenever the target category is
abelian. This assertion uses the specific splittings, rather than an
exactness hypothesis on the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  (H : C ⥤ D) [H.Additive]

/-- The coefficient image of the constructed augmentation short complex. -/
def mappedAugmentedSequence : ShortComplex (ChainComplex D ℤ) :=
  (augmentedSequence P A ε hε).map (H.mapHomologicalComplex (ComplexShape.down ℤ))

/-- Each mapped degree has the mapped coordinate splitting. -/
def mappedAugmentedSequenceSplitting (n : ℤ) :
    ((mappedAugmentedSequence P A ε hε H).map
      (HomologicalComplex.eval D (ComplexShape.down ℤ) n)).Splitting := by
  change (((augmentedSequence P A ε hε).map
    (HomologicalComplex.eval C (ComplexShape.down ℤ) n)).map H).Splitting
  exact (augmentedSequenceSplitting P A ε hε n).map H

/-- The mapped splitting retraction is the coefficient map of the target projection. -/
theorem mappedAugmentedSequenceSplitting_r (n : ℤ) :
    (mappedAugmentedSequenceSplitting P A ε hε H n).r =
      H.map (targetRetraction P A ε hε n) := rfl

/-- The mapped splitting section is the inverse-signed original inclusion under coefficients. -/
theorem mappedAugmentedSequenceSplitting_s (n : ℤ) :
    (mappedAugmentedSequenceSplitting P A ε hε H n).s =
      ((n - 1).negOnePow)⁻¹ • H.map (originalInclusion P A ε hε n) := by
  change H.map (((n - 1).negOnePow)⁻¹ • originalInclusion P A ε hε n) = _
  rw [Functor.map_units_smul]

/-- The mapped projection in degree n is the signed coefficient original retraction. -/
theorem mappedAugmentedSequence_g_f (n : ℤ) :
    (mappedAugmentedSequence P A ε hε H).g.f n =
      (n - 1).negOnePow • H.map (originalRetraction P A ε hε n) := by
  change H.map ((shiftedOriginalProjection P A ε hε).f n) = _
  rw [shiftedOriginalProjection_f, Functor.map_units_smul]

/-- The mapped source inclusion is the coefficient map of the target-row inclusion. -/
theorem mappedAugmentedSequence_f_f (n : ℤ) :
    (mappedAugmentedSequence P A ε hε H).f.f n =
      H.map (targetInclusion P A ε hε n) := rfl

/-- Additive coefficient functors preserve the short exact augmentation sequence. -/
theorem mappedAugmentedSequence_shortExact [Abelian D] :
    (mappedAugmentedSequence P A ε hε H).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (mappedAugmentedSequenceSplitting P A ε hε H n).shortExact

variable {H} {K : C ⥤ D} [K.Additive]

/-- The coefficient image of the target inclusion is natural for any coefficient map. -/
@[reassoc]
theorem mapped_targetInclusion_naturality (θ : H ⟶ K) :
    (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app A ≫
        (K.mapHomologicalComplex (ComplexShape.down ℤ)).map
          (targetInclusionChainMap P A ε hε) =
      (H.mapHomologicalComplex (ComplexShape.down ℤ)).map
          (targetInclusionChainMap P A ε hε) ≫
        (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (augmentedTotal P A ε hε) :=
  ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).naturality
    (targetInclusionChainMap P A ε hε)).symm

/-- The coefficient image of the shifted projection is natural for any coefficient map. -/
@[reassoc]
theorem mapped_shiftedProjection_naturality (θ : H ⟶ K) :
    (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (augmentedTotal P A ε hε) ≫
        (K.mapHomologicalComplex (ComplexShape.down ℤ)).map
          (shiftedOriginalProjection P A ε hε) =
      (H.mapHomologicalComplex (ComplexShape.down ℤ)).map
          (shiftedOriginalProjection P A ε hε) ≫
        (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app
          (HomologicalComplex.cofiberShift (originalTotal P)) :=
  ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).naturality
    (shiftedOriginalProjection P A ε hε)).symm

/-- Arbitrary coefficient transformations map the three terms of the augmentation sequence. -/
def coefficientSequenceMap (θ : H ⟶ K) :
    mappedAugmentedSequence P A ε hε H ⟶ mappedAugmentedSequence P A ε hε K :=
  ShortComplex.homMk
    ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).app A)
    ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (augmentedTotal P A ε hε))
    ((θ.mapHomologicalComplex (ComplexShape.down ℤ)).app
      (HomologicalComplex.cofiberShift (originalTotal P)))
    (mapped_targetInclusion_naturality P A ε hε θ)
    (mapped_shiftedProjection_naturality P A ε hε θ)

/-- The source component of the sequence map is the target-complex coefficient map. -/
@[simp]
theorem coefficientSequenceMap_τ₁ (θ : H ⟶ K) :
    (coefficientSequenceMap P A ε hε θ).τ₁ =
      (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app A := rfl

/-- The middle component of the sequence map is the augmented-complex coefficient map. -/
@[simp]
theorem coefficientSequenceMap_τ₂ (θ : H ⟶ K) :
    (coefficientSequenceMap P A ε hε θ).τ₂ =
      (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app (augmentedTotal P A ε hε) := rfl

/-- The third component is the coefficient map on the shifted original total. -/
@[simp]
theorem coefficientSequenceMap_τ₃ (θ : H ⟶ K) :
    (coefficientSequenceMap P A ε hε θ).τ₃ =
      (θ.mapHomologicalComplex (ComplexShape.down ℤ)).app
        (HomologicalComplex.cofiberShift (originalTotal P)) := rfl

end HomologicalComplex₂.NatRowAugmentation
