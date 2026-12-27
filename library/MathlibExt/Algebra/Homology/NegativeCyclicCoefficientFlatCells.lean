/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclicCoefficientNormalization
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientProductComparison
public import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Earned tensor-cell conditions for negative coefficient exactness

The coefficients already form an actual graded mixed functor and an actual
negative-cyclic product diagram. A natural identification of each coefficient
cell with tensoring by a flat ground module earns cell exactness from the
native flat-module API. The resulting negative short exact sequence may have
torsion, nonflat coefficients and no coefficient splitting.

Flatness is imposed on the fixed ground cell, not on the varying coefficient
objects. Sequence-local cell splittings are an independent alternative. The
natural cell identifications retain the original maps; an objectwise
identification or an assumed homology outcome does not suffice. No assertion
that a flat tensor functor commutes with an infinite product is made.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u

namespace MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFlatCells

variable {R : Type u} [CommRing R]
    (F : ModuleCat.{u} R ⥤ GradedMixed R)
    [∀ w : ℤ, (F ⋙ weightFunctor w).Additive]

/-- A natural flat ground-tensor chart earns exactness of the original coefficient cell sequence. -/
theorem cell_shortExact_of_flat_tensor (M : ModuleCat.{u} R) [Module.Flat R M]
    (w n : ℤ)
    (e : tensorLeft M ≅
      MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n)
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) :
    (S.map (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n)).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso e) (hS.map_of_exact (tensorLeft M))

/-- The actual flat tensor chart earns finite-limit preservation of a coefficient cell functor. -/
theorem cell_preservesFiniteLimits_of_flat_tensor (M : ModuleCat.{u} R) [Module.Flat R M]
    (w n : ℤ)
    (e : tensorLeft M ≅
      MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n) :
    PreservesFiniteLimits
      (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n) :=
  preservesFiniteLimits_of_natIso e

/-- Tensor-cell finite-colimit preservation is native right exactness and does not need flatness. -/
theorem cell_preservesFiniteColimits_of_tensor (M : ModuleCat.{u} R) (w n : ℤ)
    (e : tensorLeft M ≅
      MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n) :
    PreservesFiniteColimits
      (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n) :=
  preservesFiniteColimits_of_natIso e

variable (p : ℤ) (D : NegativeCyclicDiagram F p)
    (ground : ℤ → ℤ → ModuleCat.{u} R)
    (e : ∀ w n, tensorLeft (ground w n) ≅
      MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n)

include e in
/-- Termwise flat ground cells earn an actual negative coefficient SES for any original coefficient SES. -/
theorem sequence_shortExact_of_flat_cells
    [∀ w n, Module.Flat R (ground w n)]
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) :
    (S.map D.complex).ShortExact :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.sequence_shortExact_of_cells
    F p D S (fun w n => cell_shortExact_of_flat_tensor F (ground w n) w n (e w n) S hS)

include e in
/-- Uniform flat ground-cell charts earn exactness of the supplied actual negative-cyclic functor. -/
theorem diagram_exact_of_flat_cells [∀ w n, Module.Flat R (ground w n)] :
    exactFunctor (ModuleCat.{u} R) (CochainComplex (ModuleCat.{u} R) ℤ) D.complex := by
  let _ : ∀ w n, PreservesFiniteLimits
      (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n) :=
    fun w n => cell_preservesFiniteLimits_of_flat_tensor F (ground w n) w n (e w n)
  let _ : ∀ w n, PreservesFiniteColimits
      (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n) :=
    fun w n => cell_preservesFiniteColimits_of_tensor F (ground w n) w n (e w n)
  exact MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.diagram_exact_of_exact_cells F p D

include e in
/-- Actual sequence-local tensor-cell splittings earn the same SES without any flat-ground condition. -/
theorem sequence_shortExact_of_tensor_cell_splittings (S : ShortComplex (ModuleCat.{u} R))
    (splittings : ∀ w n, (S.map (tensorLeft (ground w n))).Splitting) :
    (S.map D.complex).ShortExact :=
  MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.sequence_shortExact_of_cells
    F p D S (fun w n => ShortComplex.shortExact_of_iso (S.mapNatIso (e w n))
      (splittings w n).shortExact)

include e in
/-- The negative connecting map for flat tensor cells is the actual native snake connecting map. -/
def connecting_of_flat_cells [∀ w n, Module.Flat R (ground w n)]
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) (n : ℤ) :
    (D.complex.obj S.X₃).homology n ⟶ (D.complex.obj S.X₁).homology (n + 1) :=
  (sequence_shortExact_of_flat_cells F p D ground e S hS).δ n (n + 1) (by rfl)

/-- An original coefficient-sequence map gives connecting naturality with the earned flat-cell SES. -/
theorem connecting_of_flat_cells_naturality [∀ w n, Module.Flat R (ground w n)]
    {S T : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (n : ℤ) :
    connecting_of_flat_cells F p D ground e S hS n ≫
        homologyMap (D.complex.map φ.τ₁) (n + 1) =
      homologyMap (D.complex.map φ.τ₃) n ≫ connecting_of_flat_cells F p D ground e T hT n :=
  HomologicalComplex.HomologySequence.δ_naturality (D.complex.mapShortComplex.map φ)
    (sequence_shortExact_of_flat_cells F p D ground e S hS)
    (sequence_shortExact_of_flat_cells F p D ground e T hT) n (n + 1) (by rfl)

/-- The existing first-weight projection also retains the flat-cell connecting comparison. -/
theorem connecting_of_flat_cells_firstWeight [∀ w n, Module.Flat R (ground w n)]
    (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) (n : ℤ) :
    connecting_of_flat_cells F p D ground e S hS n ≫
        homologyMap
          (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeightSequenceMap F p D S).τ₁
          (n + 1) =
      homologyMap
        (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeightSequenceMap F p D S).τ₃ n ≫
        (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeight_sequence_shortExact F p S
          (fun w a => cell_shortExact_of_flat_tensor F (ground w a) w a (e w a) S hS)).δ
          n (n + 1) (by rfl) :=
  HomologicalComplex.HomologySequence.δ_naturality
    (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeightSequenceMap F p D S)
    (sequence_shortExact_of_flat_cells F p D ground e S hS)
    (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeight_sequence_shortExact F p S
      (fun w a => cell_shortExact_of_flat_tensor F (ground w a) w a (e w a) S hS))
    n (n + 1) (by rfl)

end MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFlatCells
