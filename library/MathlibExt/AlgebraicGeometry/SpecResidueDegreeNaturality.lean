/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.SpecResidueMapNaturality

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The actual spectrum residue degree uses precisely the canonical residue-field scalar map at the original prime. -/
theorem residueDegree_specMap_actual_residue_map
    {R S : CommRingCat.{u}} (f : R ⟶ S) (p : PrimeSpectrum S) :
    let q := PrimeSpectrum.comap f.hom p
    let _ : Algebra q.asIdeal.ResidueField p.asIdeal.ResidueField :=
      (Ideal.ResidueField.map q.asIdeal p.asIdeal f.hom rfl).toAlgebra
    (Spec.map f).residueDegree p = Module.finrank q.asIdeal.ResidueField p.asIdeal.ResidueField := by
  let q := PrimeSpectrum.comap f.hom p
  let _ : Algebra q.asIdeal.ResidueField p.asIdeal.ResidueField :=
    (Ideal.ResidueField.map q.asIdeal p.asIdeal f.hom rfl).toAlgebra
  let _ : Algebra ((Spec R).residueField ((Spec.map f) p)) ((Spec S).residueField p) :=
    ((Spec.map f).residueFieldMap p).hom.toAlgebra
  let _ : Algebra ((Spec R).residueField q) ((Spec S).residueField p) :=
    ((Spec.map f).residueFieldMap p).hom.toAlgebra
  change Module.finrank ((Spec R).residueField q) ((Spec S).residueField p) = _
  apply Algebra.finrank_eq_of_equiv_equiv
    (Spec.residueFieldIso R q).commRingCatIsoToRingEquiv
    (Spec.residueFieldIso S p).commRingCatIsoToRingEquiv
  exact congrArg CommRingCat.Hom.hom (Spec.residueFieldMap_localization_naturality f p).symm

end AlgebraicGeometry.Scheme.Hom
