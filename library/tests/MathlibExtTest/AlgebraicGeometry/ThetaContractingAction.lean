/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ThetaContractingAction

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry MathlibExt.AlgebraicGeometry.ThetaQuotientSources
open WantedExt.AlgebraicGeometry.ThetaQuotientSources
open scoped CategoryTheory.MonObj

variable {R : Type} [CommRing R]

private def groupPoint (u : Rˣ) : Spec (.of R) ⟶ (multiplicativeGroup R).left :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id R) u))

private def linePoint (x : R) : Spec (.of R) ⟶ (affineLine R).left :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))

private lemma points_over (u : Rˣ) (x : R) :
    groupPoint u ≫ (multiplicativeGroup R).hom = linePoint x ≫ (affineLine R).hom := by
  change Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id R) u)) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : R →+* LaurentPolynomial R)) =
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  simp [ConcreteCategory.hom_ofHom]

-- On ring-valued points the completed action scales by the unit, not its inverse.
example (u : Rˣ) (x : R) :
    letI : ContractingAction R := contractingAction R
    coordinate (pullback.lift (groupPoint u) (linePoint x) (points_over u x) ≫
      γ[multiplicativeGroup R,affineLine R].left) Polynomial.X =
      (Scheme.ΓSpecIso (.of R)).inv (↑u * x) := by
  refine ((contractingAction R).normalized _ _ _ (points_over u x)).trans ?_
  have hg : coordinate (groupPoint u) (LaurentPolynomial.T 1) =
      (Scheme.ΓSpecIso (.of R)).inv (u : R) := by
    unfold groupPoint coordinate
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change (Scheme.ΓSpecIso (.of R)).inv
      (LaurentPolynomial.eval₂ (RingHom.id R) u (LaurentPolynomial.T 1)) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have hx : coordinate (linePoint x) Polynomial.X = (Scheme.ΓSpecIso (.of R)).inv x := by
    unfold linePoint coordinate
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change (Scheme.ΓSpecIso (.of R)).inv (Polynomial.eval x Polynomial.X) = _
    rw [Polynomial.eval_X]
  rw [hg, hx, map_mul]
