/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WilcoxonSignOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Probability.Statistics.WilcoxonSignOrbit

-- Mixed signs, nonidentity ordering of magnitudes, and nonzero statistic.
example : signedRankStatistic (![-3, 2, -1] : Fin 3 → ℝ) = 2 := by
  simp only [signedRankStatistic, sampleRank, Finset.sum_filter, Finset.card_filter,
    Fin.sum_univ_three]
  norm_num

-- The empty sample has zero statistic.
example : signedRankStatistic (fun i : Fin 0 => Fin.elim0 i) = 0 := by
  simp [signedRankStatistic]

-- The chosen coordinates determine the signs even for a mixed-sign sample.
example : signedMagnitude (![-3, 2, -1] : Fin 3 → ℝ) {0, 2} = ![3, -2, 1] := by
  funext i
  fin_cases i <;> norm_num [signedMagnitude]

-- There are two sign choices giving the middle subset sum, even though the
-- original signs are mixed and the magnitude ranks occur in reverse order.
example :
    ((Finset.univ : Finset (Finset (Fin 3))).filter fun S =>
      signedRankStatistic (coordinateSignFlip S (![-3, 2, -1] : Fin 3 → ℝ)) = 3).card = 2 := by
  have hn : ∀ i, (![-3, 2, -1] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num
  have hr : ∀ i, sampleRank (fun j => |(![-3, 2, -1] : Fin 3 → ℝ) j|) i =
      ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) i : ℕ) + 1 := by
    intro i
    fin_cases i <;> simp only [sampleRank, Finset.card_filter, Fin.sum_univ_three] <;> norm_num
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rfl
  rw [card_signedRankStatistic_signFlips _ hn (Equiv.swap 0 2) hr]
  decide

#print axioms measureReal_signedRankStatistic_eq
open WantedExt.Probability.Statistics.WilcoxonSignedRankWanted in
#print axioms measureReal_signedRankStatistic_eq_of_gaussian
#print axioms map_coordinateSignFlip_eq
#print axioms ae_nonzero_abs_injective
#print axioms card_signedRankStatistic_signFlips
