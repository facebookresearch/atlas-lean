/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesExistsMvPolynomialCoeffQMZVEqSumStanleyPartitions

/-!
# Tests for the Stanley-coordinate coefficient formula
-/

open PowerSeries Finset MetaMathlibExt

private noncomputable def word : List (ℕ × Polynomial ℚ) :=
  [(2, Polynomial.X ^ 2 + Polynomial.X), (1, 1 + Polynomial.X)]

private theorem word_degree : ∀ p ∈ word, p.2.natDegree ≤ p.1 := by
  intro p hp
  simp only [word, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Polynomial.natDegree_add_le_of_degree_le
      (by simp [Polynomial.natDegree_pow]) (by simp)
  · exact Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)

-- At depth two the same family accounts for both one-part and two-part partitions.
example : ∃ f₁ : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ, ∃ f₂ : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ,
    ∀ N, coeff N (qMZV word) =
      (∑ p ∈ stanleyPartitions 1 N,
        MvPolynomial.eval (Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)) f₁) +
      (∑ p ∈ stanleyPartitions 2 N,
        MvPolynomial.eval (Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)) f₂) := by
  obtain ⟨f, hf⟩ := exists_mvPolynomial_coeff_qMZV_eq_sum_stanleyPartitions word
    (by simp [word]) word_degree (by simp [word, Polynomial.coeff_X_pow])
  refine ⟨f 1, f 2, fun N => ?_⟩
  have hinterval : Icc (1 : ℕ) word.length = {1, 2} := by decide
  rw [hf N, hinterval, sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]

-- The theorem forces the constant coefficient to vanish even with a nonzero tail constant.
example : coeff 0 (qMZV word) = 0 := by
  obtain ⟨f, hf⟩ := exists_mvPolynomial_coeff_qMZV_eq_sum_stanleyPartitions word
    (by simp [word]) word_degree (by simp [word, Polynomial.coeff_X_pow])
  rw [hf]
  apply sum_eq_zero
  intro s hs
  have hs₀ : 0 < s := (mem_Icc.mp hs).1
  apply sum_eq_zero
  intro p hp
  obtain ⟨_, hm, hn, hw⟩ := mem_stanleyPartitions.mp hp
  let j : Fin s := ⟨0, hs₀⟩
  have hj : p.1 j * p.2 j ≤ ∑ i, p.1 i * p.2 i :=
    single_le_sum (fun i _ => Nat.zero_le (p.1 i * p.2 i)) (mem_univ j)
  rw [hw] at hj
  exact (Nat.not_le_of_lt (Nat.mul_pos (hm j) (hn j)) hj).elim
