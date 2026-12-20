/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CappedPairDiscrepancy
import Mathlib.Tactic

/-! # A lattice effect and a sharp reverse factor

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §3.6, Problem 3.4 and footnote 3, p. 74, compare notions of pairwise independence. The ternary witnesses and their constants are checked here. -/

namespace CappedPairDiscrepancyTest
open InformationTheory.CappedPairDiscrepancy Finset

-- At relative cap two, the continuous upper bound 1/2 is too large on three letters.
-- Testing the four possible cardinalities proves the attainable worst distance is 1/3.
example : (∀ w : Fin 3 → Fin 3 → ℝ, Balanced w → (∀ i j, w i j ≤ 2) → distance w ≤ 1/3) ∧
    ∃ w : Fin 3 → Fin 3 → ℝ, Balanced w ∧ (∀ i j, w i j ≤ 2) ∧ distance w = 1/3 := by
  obtain ⟨k,hk,hm,hu,w,hw,hcap,hatt⟩ := sharp (I := Fin 3) 1 (by norm_num)
  simp only [Fintype.card_fin] at *
  have hval : envelope 3 k 1 = 1 := by
    have hl := hm 1 (by decide)
    have lower : (1:ℝ) ≤ envelope 3 k 1 := by
      rw [show envelope 3 1 1 = 1 by norm_num [envelope]] at hl; exact hl
    apply le_antisymm _ lower; interval_cases k <;> norm_num [envelope]
  rw [hval] at hu hatt
  constructor
  · intro v hv cap; apply hu v hv; norm_num; exact cap
  · exact ⟨w,hw,by norm_num at hcap; exact hcap,hatt⟩

-- A balanced two-by-two perturbation inside a ternary alphabet attains the reverse
-- factor n²/2. The untouched row and column do not weaken this lower bound.
private def sign (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0
private noncomputable def table (i j : Fin 3) := 1 + sign i * sign j / 2
example : Balanced table ∧ distance table = 1/9 ∧ 2*|table 0 0-1| = 9*distance table := by
  have H : Balanced table := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [table,sign]
    · intro i; fin_cases i <;> norm_num [table,sign,Fin.sum_univ_succ]
    · intro j; fin_cases j <;> norm_num [table,sign,Fin.sum_univ_succ]
  have tv : distance table = 1/9 := by norm_num [distance,excess,table,sign,Fin.sum_univ_succ]
  refine ⟨H,tv,?_⟩; rw [tv]; norm_num [table,sign]

end CappedPairDiscrepancyTest
