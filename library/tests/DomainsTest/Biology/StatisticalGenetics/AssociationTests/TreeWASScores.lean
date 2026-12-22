/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.TreeWASScores

/-! # Tests for `Domains.Biology.StatisticalGenetics.AssociationTests.TreeWASScores`

* Four leaves with binary states `(p, g) = (1, 1), (0, 0), (1, 0), (1, 1)`: the terminal score is
  `|2 + 1 - 1 - 0| / 4 = 1/2`, computed from the definition and from `terminalScore_of_binary`.
* Two branches along which phenotype and genotype both change, in the same direction on one and in
  opposite directions on the other: the simultaneous score is `0` although two branches carry
  simultaneous changes, as `simultaneousScore_eq_card_iff_of_binary` allows.
* A branch with all four states `1` has subsequent score `1`, and a branch along which only the
  phenotype changes, from `0` to `1`, while the genotype stays `1`, has subsequent score `0`, the
  integral of `2 s - 1` over `[0, 1]`. -/

@[expose] public section

open Finset
open Domains.Biology.StatisticalGenetics.TreeWASScores

namespace DomainsTest.Biology.StatisticalGenetics.TreeWASScores

/-! ### The terminal score -/

example : terminalScore (![1, 0, 1, 1] : Fin 4 → ℝ) ![1, 0, 0, 1] = 1 / 2 := by
  simp only [terminalScore, Fin.sum_univ_four, Fintype.card_fin]
  norm_num

example : terminalScore (![1, 0, 1, 1] : Fin 4 → ℝ) ![1, 0, 0, 1] = 1 / 2 := by
  rw [terminalScore_of_binary (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp)]
  simp only [card_filter, Fin.sum_univ_four, Fintype.card_fin]
  norm_num

/-! ### The simultaneous score -/

example : simultaneousScore (![0, 0] : Fin 2 → ℝ) ![1, 1] ![0, 1] ![1, 0] = 0 := by
  simp [simultaneousScore, Fin.sum_univ_two]

example :
    #{i : Fin 2 | (![0, 0] : Fin 2 → ℝ) i ≠ ![1, 1] i ∧ (![0, 1] : Fin 2 → ℝ) i ≠ ![1, 0] i} =
      2 := by
  rw [filter_true_of_mem fun i _ => by fin_cases i <;> norm_num]
  simp

/-! ### The subsequent score -/

example : subsequentScore (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 := by
  norm_num [subsequentScore]

example : subsequentScore (fun _ : Unit => (0 : ℝ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) = 0 := by
  norm_num [subsequentScore]

example :
    ∫ s in (0 : ℝ)..1, (2 * (0 + s * (1 - 0)) - 1) * (2 * (1 + s * (1 - 1)) - 1) = 0 := by
  rw [subsequent_summand_eq_integral]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.TreeWASScores
