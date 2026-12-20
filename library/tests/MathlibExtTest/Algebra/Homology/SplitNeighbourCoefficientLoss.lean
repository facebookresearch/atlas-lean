/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.SplitNeighbourMatrixControls
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.ZMod.Basic

/-!
# Coefficient reduction of a nonabelian split-neighbour model

The native functor on matrix completions reduces every original integer entry modulo
two. It kills a monic and epic original scalar and identifies two distinct sections,
while the actual split-row model and its homotopy equivalence remain available. A
nonzero endomorphism of the middle model also disappears, whereas its identity survives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace SplitNeighbourCoefficientLoss

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.NeighbourSplitRows
open SplitNeighbourMatrixControls

/-- The native finite matrix completion over the opposite ring of two elements. -/
abbrev D := Mat_ (SingleObj (ZMod 2)ᵐᵒᵖ)

/-- Reduction of original integer entries is the native opposite ring homomorphism. -/
def coefficientRingHom : ℤᵐᵒᵖ →+* (ZMod 2)ᵐᵒᵖ :=
  RingHom.op (Int.castRingHom (ZMod 2))

/-- The native one-object functor retains the ring homomorphism on every arrow. -/
def baseCoefficient : SingleObj ℤᵐᵒᵖ ⥤ SingleObj (ZMod 2)ᵐᵒᵖ :=
  coefficientRingHom.toMonoidHom.toFunctor

/-- Additivity of the one-object coefficient functor is the actual ring addition law. -/
instance baseCoefficient_additive : baseCoefficient.Additive where
  map_add := by
    intro X Y f g
    exact coefficientRingHom.map_add f g

/-- The native matrix functor reduces entries without changing their finite indices. -/
def coefficient : C ⥤ D :=
  baseCoefficient.mapMat_

/-- The native matrix coefficient functor is additive entry by entry. -/
instance coefficient_additive : coefficient.Additive where
  map_add := by
    intro X Y f g
    apply Mat_.hom_ext
    intro i j
    exact coefficientRingHom.map_add (f i j) (g i j)

/-- The original rank-one object maps to the native rank-one target object. -/
def reducedUnit : D :=
  (Mat_.embedding (SingleObj (ZMod 2)ᵐᵒᵖ)).obj (SingleObj.star (ZMod 2)ᵐᵒᵖ)

/-- The mapped object has the same actual one-element index and target object. -/
lemma coefficient_unit : coefficient.obj unit = reducedUnit := rfl

/-- The original scalar entry maps to its actual residue class. -/
lemma coefficient_scalar_entry (n : ℤ) :
    MulOpposite.unop (coefficient.map (scalar n) PUnit.unit PUnit.unit) =
      (n : ZMod 2) := rfl

/-- Reduction kills the original nonzero scalar two. -/
lemma coefficient_scalar_two : coefficient.map (scalar 2) = 0 := by
  apply Mat_.hom_ext
  intro i j
  apply MulOpposite.unop_injective
  change (2 : ZMod 2) = 0
  decide

/-- The original scalar one maps to the target identity. -/
lemma coefficient_scalar_one : coefficient.map (scalar 1) = 𝟙 reducedUnit := by
  rw [scalar_one, Functor.map_id]

/-- The actual target rank-one identity remains nonzero. -/
lemma reduced_identity_ne_zero : (𝟙 reducedUnit : reducedUnit ⟶ reducedUnit) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : reducedUnit ⟶ reducedUnit =>
    MulOpposite.unop (f PUnit.unit PUnit.unit)) h
  change (1 : ZMod 2) = 0 at hx
  exact one_ne_zero hx

/-- A surviving original coefficient is explicit, rather than inferred from faithfulness. -/
lemma coefficient_scalar_one_ne_zero : coefficient.map (scalar 1) ≠ 0 := by
  rw [coefficient_scalar_one]
  exact reduced_identity_ne_zero

/-- The actual entry reduction functor is not faithful. -/
lemma coefficient_not_faithful : ¬ coefficient.Faithful := by
  intro h
  letI := h
  have hs : scalar 2 = 0 := coefficient.map_injective (by
    rw [coefficient_scalar_two, coefficient.map_zero])
  exact interval_scalar_two_nonzero hs

/-- The mapped original monomorphism fails monicity on the nonzero target object. -/
lemma coefficient_scalar_two_not_mono : ¬ Mono (coefficient.map (scalar 2)) := by
  intro h
  letI := h
  have hh : (𝟙 reducedUnit) ≫ coefficient.map (scalar 2) =
      (0 : reducedUnit ⟶ reducedUnit) ≫ coefficient.map (scalar 2) := by
    rw [coefficient_scalar_two]
    simp only [comp_zero]
  have hz : (𝟙 reducedUnit : reducedUnit ⟶ reducedUnit) = 0 :=
    (cancel_mono (coefficient.map (scalar 2))).1 hh
  exact reduced_identity_ne_zero hz

/-- The mapped original epimorphism also fails epicity on the nonzero target object. -/
lemma coefficient_scalar_two_not_epi : ¬ Epi (coefficient.map (scalar 2)) := by
  intro h
  letI := h
  have hh : coefficient.map (scalar 2) ≫ (𝟙 reducedUnit) =
      coefficient.map (scalar 2) ≫ (0 : reducedUnit ⟶ reducedUnit) := by
    rw [coefficient_scalar_two]
    simp only [zero_comp]
  have hz : (𝟙 reducedUnit : reducedUnit ⟶ reducedUnit) = 0 :=
    (cancel_epi (coefficient.map (scalar 2))).1 hh
  exact reduced_identity_ne_zero hz

/-- The actual finite-interval complex is mapped by the native additive coefficient functor. -/
def reducedInterval : HomologicalComplex D FiniteInterval.shape :=
  (coefficient.mapHomologicalComplex FiniteInterval.shape).obj interval

/-- The mapped split rows use the coefficient images of the original rows. -/
def reducedRows : NeighbourSplitRows reducedInterval :=
  intervalRows.map coefficient

/-- The middle model object is the actual reduced rank-one object. -/
lemma reduced_model_middle : reducedRows.H 1 = reducedUnit := rfl

/-- The mapped rows retain their native split-neighbour homotopy equivalence. -/
def reducedModelEquiv :
    HomotopyEquiv reducedInterval
      ((zeroDifferentialFunctor FiniteInterval.shape).obj reducedRows.H) :=
  reducedRows.homotopyEquiv

/-- The mapped model's section and projection still split exactly. -/
lemma reduced_section_projection :
    reducedRows.section ≫ reducedRows.projection =
      𝟙 ((zeroDifferentialFunctor FiniteInterval.shape).obj reducedRows.H) :=
  reducedRows.section_projection

/-- The coefficient model comparison identifies the original mapped projection. -/
lemma reduced_projection_character :
    (coefficient.mapHomologicalComplex FiniteInterval.shape).map intervalRows.projection ≫
        (modelCoefficientIso coefficient intervalRows.H).hom = reducedRows.projection :=
  intervalRows.map_projection coefficient

/-- Each actual affine shear entry is killed by reduction. -/
lemma coefficient_shear (i : Fin 3) : coefficient.map (shear i) = 0 := by
  fin_cases i
  · exact coefficient.map_zero
  · exact coefficient_scalar_two
  · exact coefficient.map_zero

/-- The two distinct original sections become equal as complete mapped chain maps. -/
lemma coefficient_shear_section :
    (coefficient.mapHomologicalComplex FiniteInterval.shape).map
        ((intervalRows.changeBoundary shear).section) =
      (coefficient.mapHomologicalComplex FiniteInterval.shape).map intervalRows.section := by
  apply HomologicalComplex.hom_ext
  intro i
  change coefficient.map ((intervalRows.changeBoundary shear).section.f i) =
    coefficient.map (intervalRows.section.f i)
  apply intervalRows.map_changeBoundary_section_eq shear coefficient i
  rw [coefficient_shear, zero_comp]

/-- The original distinction and its coefficient loss hold for the same two section maps. -/
lemma original_and_reduced_sections :
    (intervalRows.changeBoundary shear).section ≠ intervalRows.section ∧
      (coefficient.mapHomologicalComplex FiniteInterval.shape).map
          ((intervalRows.changeBoundary shear).section) =
        (coefficient.mapHomologicalComplex FiniteInterval.shape).map intervalRows.section :=
  ⟨shear_section_ne, coefficient_shear_section⟩

/-- Scalar endomorphisms of the actual model family are zero at its two endpoints. -/
def modelScalarFamily (n : ℤ) : ∀ i : Fin 3, intervalRows.H i ⟶ intervalRows.H i := by
  intro i
  fin_cases i
  · exact 0
  · exact scalar n
  · exact 0

/-- The native zero-differential functor gives an actual scalar chain endomorphism. -/
def modelScalar (n : ℤ) :
    (zeroDifferentialFunctor FiniteInterval.shape).obj intervalRows.H ⟶
      (zeroDifferentialFunctor FiniteInterval.shape).obj intervalRows.H :=
  (zeroDifferentialFunctor FiniteInterval.shape).map (modelScalarFamily n)

/-- The middle component is the originally chosen integer scalar. -/
lemma modelScalar_middle (n : ℤ) : (modelScalar n).f 1 = scalar n := rfl

/-- The original model has a genuinely nonzero scalar-two chain endomorphism. -/
lemma modelScalar_two_ne_zero : modelScalar 2 ≠ 0 := by
  intro h
  have hx := congrArg (fun f => f.f 1) h
  exact interval_scalar_two_nonzero hx

/-- The complete nonzero model endomorphism disappears after coefficient reduction. -/
lemma coefficient_modelScalar_two :
    (coefficient.mapHomologicalComplex FiniteInterval.shape).map (modelScalar 2) = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  fin_cases i
  · exact coefficient.map_zero
  · exact coefficient_scalar_two
  · exact coefficient.map_zero

/-- The identity of the model remains nonzero after mapping, by its middle component. -/
lemma coefficient_model_identity_ne_zero :
    (coefficient.mapHomologicalComplex FiniteInterval.shape).map
        (𝟙 ((zeroDifferentialFunctor FiniteInterval.shape).obj intervalRows.H)) ≠ 0 := by
  intro h
  rw [Functor.map_id] at h
  have hx := congrArg (fun f => f.f 1) h
  change (𝟙 reducedUnit : reducedUnit ⟶ reducedUnit) = 0 at hx
  exact reduced_identity_ne_zero hx

end SplitNeighbourCoefficientLoss
