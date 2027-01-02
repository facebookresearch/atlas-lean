/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.BasisFrames

/-!
# Deleting zero determinant factors

For a bounded complex over a commutative ring with projective determinant sources and chosen
free term bases, the determinant unit of a zero term takes its signed basis vector to one.
Removing zero terms from any ordered degree list therefore preserves the based tensor generator.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
    MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants ProjectiveDeterminantModules
open BoundedScalarDeterminants DeterminantZeroUnits
open scoped TensorProduct

variable {R : Type} [CommRing R]

private theorem zeroEquiv_wedge (M : ModuleCat.{0} R) (h : IsZero M) {n : ℕ} (b : Module.Basis
    (Fin n) R M)
    (hm : ExteriorAlgebra.ιMulti R n b ∈ determinantSubmodule R M) : zeroEquiv R M h
      (basisWedge R b hm) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hM := ModuleCat.subsingleton_of_isZero h
  have hn := (Module.finrank_eq_card_basis b).symm
  have hn' : n = 0 := by
    simpa only [Fintype.card_fin, Module.finrank_eq_zero_of_subsingleton R M] using hn
  subst n
  change augmentation R M (ExteriorAlgebra.ιMulti R 0 b) = 1
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]

private theorem castIsoEval {L P L' P' : ModuleCat.{0} R} (hL : L = L') (hP : P = P')
    (e : L' ≅ P') (he : (L' ≅ P') = (L ≅ P)) (v : L) (w : L') (hw : HEq v w) :
    HEq ((cast he e).hom v) (e.hom w) := by
  subst hL; subst hP; cases hw; rfl

private theorem zero_term_vec [ProjectiveSources R] (C : BoundedProjectiveDeterminants.Complex R)
    (B : FreeBases R C) (i : ℤ) (hz : IsZero (C.cochain.X i)) :
    (termUnit R C i hz).hom (termVector R C B i) = (1 : R) := by
  classical
  have w := zeroEquiv_wedge _ hz (B.basis i) (B.wedge_mem i)
  by_cases h : Even i
  · have ht : term R C i = detLine (C.cochain.X i) := by simp [term, h, detLine]
    simp only [termUnit, termVector, dite_eq_left h]
    apply eq_of_heq
    exact (castIsoEval ht rfl (zeroEquiv R _ hz).toModuleIso _ _ _ (cast_heq ..)).trans
      (heq_of_eq w)
  · have ht : term R C i = dualLine (detLine (C.cochain.X i)) := by simp [term, h, dualLine,
    detLine]
    let e := ((zeroEquiv R _ hz).symm.dualMap.trans (dualScalarEquiv R)).toModuleIso
    have hw : e.hom (basisCoordinate R (B.basis i)) = 1 := by
      change basisCoordinate R (B.basis i) ((zeroEquiv R _ hz).symm 1) = _
      rw [← w, LinearEquiv.symm_apply_apply]
      exact (atDegree C B i).one.trans w.symm
    simp only [termUnit, termVector, dite_eq_right h]
    apply eq_of_heq
    exact (castIsoEval ht rfl e _ _ _ (cast_heq ..)).trans (heq_of_eq hw)

private theorem vec_heq (C : BoundedProjectiveDeterminants.Complex R) (B : FreeBases R C)
    {ds es : List ℤ} (he : ds = es) : HEq (tensorVector R C B ds) (tensorVector R C B es) := by
      subst he
      rfl

/-- Deleting zero terms from an ordered degree list carries its based tensor generator to the
generator on the filtered list. -/
theorem trim_vec [ProjectiveSources R] (C : BoundedProjectiveDeterminants.Complex R)
    (B : FreeBases R C) (ds : List ℤ) : (removeZeroTerms R C ds).hom (tensorVector R C B ds) =
      tensorVector R C B (nonzeroDegrees R C ds) := by
  classical
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    let v := tensorVector R C B (i :: ds)
    let w := tensorVector R C B ds
    let N := tensorTerms R C (nonzeroDegrees R C ds)
    apply eq_of_heq
    by_cases hz : IsZero (C.cochain.X i)
    · let e := tensorIso (termUnit R C i hz) (removeZeroTerms R C ds) ≪≫ (λ_ N)
      have he : e.hom v = tensorVector R C B (nonzeroDegrees R C ds) := by
        change (termUnit R C i hz).hom (termVector R C B i) • (removeZeroTerms R C ds).hom w = _
        rw [zero_term_vec, show (removeZeroTerms R C ds).hom w = _ from ih, one_smul]
      have hl : nonzeroDegrees R C (i::ds) = nonzeroDegrees R C ds := by simp [nonzeroDegrees, hz]
      simp only [removeZeroTerms, dite_eq_left hz]
      exact (castIsoEval rfl (congrArg (tensorTerms R C) hl) e _ _ _ HEq.rfl).trans
        ((heq_of_eq he).trans (vec_heq C B hl.symm))
    · let e := tensorIso (Iso.refl (term R C i)) (removeZeroTerms R C ds)
      have he : e.hom v = tensorVector R C B (i::nonzeroDegrees R C ds) :=
        congrArg (TensorProduct.tmul R (termVector R C B i)) ih
      have hl : nonzeroDegrees R C (i::ds) = i::nonzeroDegrees R C ds := by simp
          [nonzeroDegrees, hz]
      simp only [removeZeroTerms, dite_eq_right hz]
      exact (castIsoEval rfl (congrArg (tensorTerms R C) hl) e _ _ _ HEq.rfl).trans
        ((heq_of_eq he).trans (vec_heq C B hl.symm))

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
