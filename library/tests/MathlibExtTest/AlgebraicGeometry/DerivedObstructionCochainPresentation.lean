/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedObstructionCochainPresentation
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-! # Tests for cochain presentations of derived perfect obstruction theories -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AlgebraicWeightBundleModels DerivedTwoTermObstructionModels
open GlobalPerfectObstructionTheory GlobalPOTVirtualClass
open WantedExt.AlgebraicGeometry.VirtualLocalizationSources
attribute [local instance] HasDerivedCategory.standard

variable (X : Over base) (P : DerivedPOT X)

-- The representing cochain map gives an obstruction theory with the original two-term complex.
example : ∃ T : TwoTermPOT X, T.model = P.model ∧ T.cotangent.complex.IsKInjective :=
  let Q := original_derived_pot_presentation X P
  ⟨Q.native, rfl, Q.replacement.injective⟩

-- The replacement keeps the resolution on every affine chart, and stays a quasi-isomorphism there.
example (a : AffineChart X.hom) :
    let Q := original_derived_pot_presentation X P
    Q.replacement.cotangent.resolution a = P.cotangent.resolution a ∧
      QuasiIso (((moduleSections a.source).mapHomologicalComplex (.up ℤ)).map
        Q.replacement.map) :=
  let Q := original_derived_pot_presentation X P
  ⟨Q.replacement.affine a, Q.replacement.affineQuasiIso a⟩

-- If the derived map already comes from a cochain map, the representing map is homotopic to it.
example (g : sourceComplex P.model ⟶ P.cotangent.complex) (hg : DerivedCategory.Q.map g = P.map) :
    let Q := original_derived_pot_presentation X P
    Nonempty (Homotopy Q.map (g ≫ Q.replacement.map)) := by
  intro Q
  have hI := Q.replacement.injective
  let e := DerivedCategory.quotientCompQhIso X.left.Modules
  have h : DerivedCategory.Q.map Q.map = DerivedCategory.Q.map (g ≫ Q.replacement.map) := by
    rw [Q.normalized, Functor.map_comp, hg]
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKInjective.Qh_map_bijective _ _).injective ?_)⟩
  rw [← cancel_mono (e.hom.app _)]
  exact (e.hom.naturality _).trans ((congrArg _ h).trans (e.hom.naturality _).symm)

/-- info: 'WantedExt.AlgebraicGeometry.VirtualLocalizationSources.original_derived_pot_presentation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms original_derived_pot_presentation
