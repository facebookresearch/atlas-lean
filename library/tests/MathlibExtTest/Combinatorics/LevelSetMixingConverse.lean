/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LevelSetMixingConverse
import Mathlib.Tactic

/-! # Disjoint rectangles are a genuinely weaker test on the triangle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.1, Theorem 4.16, p. 91, tests disjoint pairs. The finite
example here uses the centered transition matrix of the loopless three-cycle. Its disjoint
rectangles pass with parameter $1/4$, but an overlapping singleton rectangle fails. -/

open Finset Matrix MathlibExt.Combinatorics.LevelSetMixing

private noncomputable def B : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ - Matrix.of (fun _ _ ↦ (1 / 3 : ℝ))

private lemma entry (i j : Fin 3) : B i j = if i = j then -(1 / 3) else 1 / 6 := by
  by_cases h : i = j <;> norm_num [B, SimpleGraph.adjMatrix_top, h]

private lemma disj (S T : Finset (Fin 3)) (h : Disjoint S T) :
    |∑ i ∈ S, ∑ j ∈ T, B i j| ≤ (1 / 4 : ℝ) * √(S.card : ℝ) * √(T.card : ℝ) := by
  have eq : (∑ i ∈ S, ∑ j ∈ T, B i j) = (S.card : ℝ) * T.card / 6 := by
    have e (i) (hi : i ∈ S) (j) (hj : j ∈ T) : B i j = 1 / 6 := by
      have ne : i ≠ j := fun he ↦ disjoint_left.mp h hi (he ▸ hj)
      simp [entry, ne]
    calc _ = ∑ _ ∈ S, ∑ _ ∈ T, (1 / 6 : ℝ) :=
            sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ e i hi j hj
         _ = _ := by simp; ring
  have size : ∀ U W : Finset (Fin 3), Disjoint U W → U.card * W.card ≤ 2 := by decide +kernel
  have ub : (S.card : ℝ) * T.card ≤ 2 := by exact_mod_cast size S T h
  rw [eq, abs_of_nonneg (by positivity), mul_assoc, ← Real.sqrt_mul (by positivity)]
  let r := √((S.card : ℝ) * T.card)
  have hr : r ^ 2 = (S.card : ℝ) * T.card := Real.sq_sqrt (by positivity)
  have hle : r ≤ 3 / 2 := by nlinarith
  change _ ≤ 1 / 4 * r
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (Real.sqrt_nonneg ((S.card : ℝ) * T.card))]

example : ¬Rectangles B (1 / 4) := by
  intro h; have hh := h {0} {0}; norm_num [entry] at hh

example : Rectangles B (4 * (1 / 4) + 1 / 3) := by
  apply from_disjoint B (by norm_num) (by norm_num) disj
  intro i; norm_num [entry]

-- Dropping the diagonal assumption fails even for symmetric matrices: disjoint tests see zero.
example (S T : Finset Bool) (h : Disjoint S T) :
    ∑ i ∈ S, ∑ j ∈ T, (1 : Matrix Bool Bool ℝ) i j = 0 := by
  apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj
  exact Matrix.one_apply_ne (fun e ↦ disjoint_left.mp h hi (e ▸ hj))

-- Two genuinely signed, centered probes; the bilinear response has negative sign.
example : (![1, -2, 1] : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ ![2, -1, -1]) = -(3 / 2) := by
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_three, entry]
