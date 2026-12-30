/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPolynomial.WeightLift
import Mathlib.Data.Fin.VecNotation

/-!
# Checks for weight homogenization

Two terms of ordinary degree one require different powers of the new variable. The constant
case also works when there are no original variables.
-/

namespace MathlibExtTest.RingTheory.MvPolynomial.WeightLift

open _root_.MvPolynomial MathlibExt.RingTheory.MvPolynomial.WeightLift

/-- Weights two and five give the first variable an extra factor of `t^3` and leave the
second variable unchanged. -/
example (K : Type*) [Field K] :
    let p := (X 0 + X 1 : MvPolynomial (Fin 2) K)
    ∃ hp : p ≠ 0, lift ![2, 5] (by decide) p hp =
      Polynomial.C (X 0) * Polynomial.X ^ 3 + Polynomial.C (X 1) := by
  intro p
  have hne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 :=
    fun h => absurd ((Finsupp.single_left_inj one_ne_zero).mp h) (by decide)
  have hs : p.support = {Finsupp.single 0 1, Finsupp.single 1 1} := by
    ext u
    simp only [mem_support_iff, p, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
    by_cases h : Finsupp.single (0 : Fin 2) 1 = u
    · subst u
      simp [hne.symm]
    · simp [h, Ne.symm h, eq_comm]
  refine ⟨support_nonempty.mp (by rw [hs]; simp), ?_⟩
  have hd : p.weightedTotalDegree ![2, 5] = 5 := by
    rw [weightedTotalDegree, hs, Finset.sup_insert, Finset.sup_singleton,
      Finsupp.weight_single, Finsupp.weight_single]
    decide
  rw [lift, hd, hs, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  simp [p, coeff_X, hne, hne.symm, Finsupp.weight_single]
  rfl

/-- The unit polynomial over a field needs no extra power, even with zero variables. -/
example (K : Type*) [Field K] :
    lift Fin.elim0 (fun i => Fin.elim0 i) (1 : MvPolynomial (Fin 0) K) one_ne_zero = 1 := by
  simp [lift, weightedTotalDegree, monomial_zero']

end MathlibExtTest.RingTheory.MvPolynomial.WeightLift
