/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.InjectivityCriterion

/-!
# Tests for the coefficient criterion

For `A → 0`, both rates have positive coefficients in the Jacobian determinant.
For `A → 2A`, the coefficient of the true-reaction rate changes sign. In the two-species
reaction `A + B → 0`, the two terms quadratic in the true-reaction rate cancel.
-/

namespace DomainsTest.Biology.Biophysics.InjectivityCriterion

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial
open WantedExt.Biology.Biophysics.InjectivityCriterionWanted

private def linearNetwork (b : ℕ) : ReactionNetwork Unit Unit :=
  ⟨fun _ _ => 1, fun _ _ => b⟩

private theorem loopless {b : ℕ} (hb : 1 ≠ b) (r : Unit) :
    (linearNetwork b).src r ≠ (linearNetwork b).prod r :=
  fun h => hb (congrFun h ())

example : IsInjective (linearNetwork 0) := by
  apply (isInjective_iff_coeff_jacobianDet_nonneg _ (loopless (by decide))
    (fun _ _ _ => Subsingleton.elim _ _)).mpr
  intro m
  simp [jacobianDetPoly, formationPoly, linearNetwork, coeff_X]
  positivity

example : ¬ IsInjective (linearNetwork 2) := by
  intro h
  have hc := (isInjective_iff_coeff_jacobianDet_nonneg _ (loopless (by decide))
    (fun _ _ _ => Subsingleton.elim _ _)).mp h (Finsupp.single (.inr (.inl ())) 1)
  simp [jacobianDetPoly, formationPoly, linearNetwork, coeff_X, Finsupp.single_eq_single_iff] at hc

private def bimolecular : ReactionNetwork (Fin 2) Unit := ⟨fun _ _ => 1, fun _ _ => 0⟩

example : jacobianDetPoly bimolecular =
    X (.inr (.inr 0)) * X (.inr (.inr 1)) + X (.inr (.inl ())) *
      (X (.inl 1) * X (.inr (.inr 1)) + X (.inl 0) * X (.inr (.inr 0))) := by
  simp [jacobianDetPoly, formationPoly, bimolecular, Matrix.det_fin_two, Fin.prod_univ_two,
    Pi.single_apply]
  ring

end DomainsTest.Biology.Biophysics.InjectivityCriterion
