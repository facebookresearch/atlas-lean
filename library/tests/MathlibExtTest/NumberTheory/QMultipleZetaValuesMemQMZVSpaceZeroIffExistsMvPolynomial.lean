/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesMemQMZVSpaceZeroIffExistsMvPolynomial

/-!
# Tests of the Stanley-coordinate characterization of general q-multiple zeta values
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesMemQMZVSpaceZeroIffExistsMvPolynomial

example : ∃ (f : (r : ℕ) → MvPolynomial (Fin r ⊕ Fin r) ℚ) (R : ℕ),
    (∀ r, R < r → f r = 0) ∧
    (∑ r ∈ Finset.Icc 1 1, ∑ p ∈ stanleyPartitions r 1,
      MvPolynomial.eval (Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)) (f r)) = 1 := by
  have hmem : szQMZV [1] ∈ qMZVSpace 0 := by
    rw [qMZVSpace_zero_eq_span_szQMZV.1]
    exact Submodule.subset_span ⟨[1], by simp, rfl⟩
  obtain ⟨_, f, R, hR, hN⟩ := (mem_qMZVSpace_zero_iff_exists_mvPolynomial _).mp hmem
  refine ⟨f, R, hR, ?_⟩
  simpa [coeff_one_szQMZV_singleton_one] using (hN 1).symm

private noncomputable def mixedWeights (r : ℕ) : MvPolynomial (Fin r ⊕ Fin r) ℚ :=
  if h : 0 < r ∧ r ≤ 2 then
    MvPolynomial.X (Sum.inl ⟨0, h.1⟩) * MvPolynomial.X (Sum.inr ⟨0, h.1⟩)
  else 0

private noncomputable def mixedSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun N => if N = 0 then 7 else
    ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ stanleyPartitions r N,
      MvPolynomial.eval (Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)) (mixedWeights r)

example : mixedSeries ∈ qMZVSpace 0 ∧ coeff 0 mixedSeries = 7 := by
  constructor
  · apply (mem_qMZVSpace_zero_iff_exists_mvPolynomial mixedSeries).mpr
    refine ⟨7, mixedWeights, 2, fun r hr => dite_eq_right (by omega), fun N => ?_⟩
    simp only [mixedSeries, coeff_mk]
  · simp [mixedSeries, coeff_mk]

example (S : ℚ⟦X⟧) (hS : S ∈ qMZVSpace 0) (h₀ : coeff 0 S = 7)
    (h₁ : coeff 1 S ≠ 0) :
    ∃ (f : (r : ℕ) → MvPolynomial (Fin r ⊕ Fin r) ℚ) (R : ℕ),
      0 < R ∧ (∀ r, R < r → f r = 0) ∧
      ∀ N, coeff N S = if N = 0 then 7 else
        ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ stanleyPartitions r N,
          MvPolynomial.eval (Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)) (f r) := by
  obtain ⟨c, f, R, hR, hN⟩ := (mem_qMZVSpace_zero_iff_exists_mvPolynomial S).mp hS
  have hc : c = 7 := (by simpa using (hN 0).symm : c = coeff 0 S).trans h₀
  subst c
  refine ⟨f, R, Nat.pos_of_ne_zero ?_, hR, hN⟩
  rintro rfl
  exact h₁ (by simpa [hR 1 (by decide)] using hN 1)

end MathlibExtTest.NumberTheory.QMultipleZetaValuesMemQMZVSpaceZeroIffExistsMvPolynomial
