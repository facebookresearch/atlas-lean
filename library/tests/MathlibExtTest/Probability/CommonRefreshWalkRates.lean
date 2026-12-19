/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonRefreshWalkRates
import Mathlib.Tactic

/-! # Common components of stochastic kernels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.2, Lemma 4.19, pp. 95–96. Vadhan gives a regular-graph spectral contraction and a matrix decomposition whose residual need not be stochastic. The nonnegative common component and finite composition inequalities are proved here. -/

open MathlibExt.Probability.CommonRefreshWalkRates Finset
namespace CommonRefreshWalkRatesTest

-- Any two different rows overlap by 1/2, yet no destination belongs to all three supports.
-- After two steps all columns have minimum 1/4, so the common refresh probability is 3/4.
private noncomputable def P (i j : Fin 3) : ℝ := if i=j then 0 else 1/2

private lemma floor3 (f : Fin 3 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (min (f 1) (f 2)) := by
  apply le_antisymm (le_min (inf'_le _ (mem_univ _)) (le_min (inf'_le _ (mem_univ _))
    (inf'_le _ (mem_univ _))))
  apply le_inf'; intro i _; fin_cases i <;> simp

example : failure P = 1 ∧ failure (step P P) = 1/4 := by
  norm_num [MathlibExt.Probability.CommonRefreshWalkRates.failure,floorRow,floor3,step,Matrix.mul_apply,P,Fin.sum_univ_succ]

-- Full refresh: both rows equal the uniform law, so nothing is left unshared.
private noncomputable def U (_ _ : Fin 2) : ℝ := 1/2

private lemma rowsU : Rows U := ⟨fun _ _ ↦ by norm_num [U], fun _ ↦ by norm_num [U]⟩

private lemma floor2 (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm (le_min (inf'_le _ (mem_univ _)) (inf'_le _ (mem_univ _)))
  apply le_inf'; intro i _; fin_cases i <;> simp

example : failure U = 0 := by
  norm_num [MathlibExt.Probability.CommonRefreshWalkRates.failure, floorRow, floor2, U]

-- `maximum` at full refresh: the shared mass is the whole unit mass.
example : IsGreatest {t | ∃ v : Fin 2 → ℝ, (∀ y, 0 ≤ v y) ∧ (∀ x y, v y ≤ U x y) ∧
    t = ∑ y, v y} 1 := by
  have h := (maximum U rowsU).2.2
  have e : ∑ y, floorRow U y = 1 := by norm_num [floorRow, floor2, U, Fin.sum_univ_succ]
  simpa [e] using h

-- `compose` after a full refresh: the composition with any stochastic table is fully shared.
example (Q : Fin 2 → Fin 2 → ℝ) (hq : Rows Q) : failure (step U Q) ≤ 0 := by
  have e : failure U = 0 := by
    norm_num [MathlibExt.Probability.CommonRefreshWalkRates.failure, floorRow, floor2, U]
  simpa [e] using (compose U Q rowsU hq).2

-- A table with unshared mass 1/2; after two steps `iterate` gives the sharper bound 1/4.
private noncomputable def S (i j : Fin 2) : ℝ := if i = 0 then (if j = 0 then 1 else 0) else 1/2

private lemma rowsS : Rows S :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [S],
   fun i ↦ by fin_cases i <;> norm_num [S, Fin.sum_univ_succ]⟩

private lemma failureS : failure S = 1/2 := by
  norm_num [MathlibExt.Probability.CommonRefreshWalkRates.failure, floorRow, floor2, S,
    Fin.sum_univ_succ]

example : failure ((fun Q ↦ step Q S)^[1] S) ≤ 1/4 := by
  have h := (iterate S rowsS 1).2
  rw [failureS] at h; norm_num at h ⊢; exact h

end CommonRefreshWalkRatesTest
