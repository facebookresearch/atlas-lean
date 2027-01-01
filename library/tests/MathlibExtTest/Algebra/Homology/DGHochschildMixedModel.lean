/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGHochschildMixedModel

/-!
# The Hochschild mixed model of a concrete unit algebra

The unit monoid over `ℤ × ℤ` is the coefficient ring concentrated in degree zero. Check the
differential and the sign of the Connes map on the zeroth bar summand, then evaluate both mixed
identities in every total degree of the constructed model.
-/

namespace MathlibExtTest.Algebra.Homology.DGHochschildMixedModel

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGHochschildMixedModel

private noncomputable abbrev A : DGAlgebra (ℤ × ℤ) := Mon.trivial (Cochains (ℤ × ℤ))

private noncomputable abbrev model :=
  WantedExt.AlgebraicGeometry.DGCyclicMixedModelsWanted.dg_hochschild_mixed_model (ℤ × ℤ) A

example (r : ℤ) : model.total.complex.d r (r + 1) ≫ (model.total.termIso (r + 1)).hom =
    (model.total.termIso r).hom ≫ ModuleCat.ofHom (hochschildDifferential A r) :=
  model.total.differential_eq r

example (r : ℤ) : model.connes.v r (r - 1) (by omega) ≫ (model.total.termIso (r - 1)).hom =
    (model.total.termIso r).hom ≫ ModuleCat.ofHom (connesDifferential A r) := model.connes_eq r

example (x : HochschildSummand A 0 0) :
    hochschildDifferential A 0 (includeHochschild A 0 0 x) = internalBlock A 0 0 x := by
  rw [hochschildDifferential, includeHochschild, DirectSum.toModule_lof, pow_zero, one_smul,
    faceBlock, add_zero]

example : connesBar A 0 = extraDegeneracy A 0 ≫ (𝟙 _ + (cyclicRotation A.X 1).hom) := by
  simp [connesBar, cyclicNorm, cyclicIterate, signedRotation]

example : connesBar A 0 ≫ connesBar A 1 = 0 := connesBar_comp_succ A 0

example : connesBar A 0 ≫ (barFace A 0 0 - barFace A 0 1) = 0 := by
  simpa [boundary, Fin.sum_univ_two, sub_eq_add_neg] using connesBar_zero_comp_boundary A

open CochainComplex.HomComplex

example (r : ℤ) : model.connes.v r (r - 1) (by omega) ≫
    model.connes.v (r - 1) (r - 2) (by omega) = 0 := by
  have h := Cochain.congr_v model.square r (r - 2) (by omega)
  rwa [Cochain.comp_v _ _ _ r (r - 1) (r - 2) (by omega) (by omega), Cochain.zero_v] at h

example (r : ℤ) : model.connes.v r (r - 1) (by omega) ≫ model.total.complex.d (r - 1) r +
    model.total.complex.d r (r + 1) ≫ model.connes.v (r + 1) r (by omega) = 0 := by
  have h := Cochain.congr_v model.closed r r (by omega)
  rwa [δ_v (-1) 0 (by omega) model.connes r r (by omega) (r - 1) (r + 1) rfl rfl,
    Int.negOnePow_zero, one_smul, Cochain.zero_v] at h

end MathlibExtTest.Algebra.Homology.DGHochschildMixedModel
