/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.SFSDivergenceKlDivSiteLawLeRelativeLength
import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

/-!
# Three-sample comparison with a delayed population expansion

The baseline size is one. The second history has size one until time two, then size three.
The histories share the positive cutoff one. The explicit divergence bound is `2 * exp (-2)`.
-/

public noncomputable section

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS KingmanBlockCounting
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
open WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted

namespace DomainsTest.Biology.PopulationGenetics.Coalescent
namespace SFSDivergenceKlDivSiteLawLeRelativeLength

private def history (a : ℝ) (ha : 0 < a) : PiecewiseHistory 2 where
  size j := if j = 0 then 1 else a
  start j := if j = 0 then 0 else 2
  start_zero := by simp
  start_lt j hj := by
    have : j = 0 := by omega
    subst j
    norm_num
  size_pos j _ := by split_ifs <;> positivity

private lemma history_size (a : ℝ) (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    (history a ha).sizeFn t = if t < 2 then 1 else a := by
  by_cases h : t < 2
  · simpa [history, h] using (history a ha).sizeFn_eq (j := 0) (by decide) ht
      (fun _ => h)
  · simpa [history, h] using (history a ha).sizeFn_eq (j := 1) (by decide)
      (show (history a ha).start 1 ≤ t by simpa [history] using le_of_not_gt h)
      (by omega)

private lemma pair_wait (a : ℝ) (ha : 0 < a) :
    firstCoalMean (history a ha).sizeFn 2 = 1 + (a - 1) * Real.exp (-2) := by
  have hc : cumRate (history a ha).sizeFn 2 = 2 := by
    simpa [history, cumRate] using ((history a ha).cumRate_piece 0 (by decide) 2
      (by norm_num [history]) (by norm_num [history])).2
  have h := (history a ha).choose_two_mul_firstCoalMean (by decide) (m := 2) (by decide)
  norm_num [history, Nat.choose] at h
  change firstCoalMean (history a ha).sizeFn 2 =
    1 + (a - 1) * Real.exp (-cumRate (history a ha).sizeFn 2) at h
  simpa only [hc] using h

private lemma total_three (a : ℝ) (ha : 0 < a) :
    totalLength (history a ha).sizeFn 3 = 3 * firstCoalMean (history a ha).sizeFn 2 := by
  unfold totalLength
  rw [show 3 - 1 = 2 by decide, Fin.sum_univ_two]
  rw [classLength_eq_sum_firstCoalMean (by decide) (history a ha) (by decide) (by decide),
    classLength_eq_sum_firstCoalMean (by decide) (history a ha) (by decide) (by decide)]
  norm_num [classWeight, Fin.sum_univ_succ, sfsKernel, blockCountingRightEigen,
    blockCountingLeftEigen, Nat.choose, Nat.ascFactorial, Nat.descFactorial, Nat.factorial]
  ring

private lemma relative_three :
    relativeFirstWaitLength (history 1 zero_lt_one).sizeFn
      (history 3 (by norm_num)).sizeFn 3 = 2 * Real.exp (-2) := by
  unfold relativeFirstWaitLength
  rw [total_three, pair_wait 1 zero_lt_one]
  norm_num [pairSum, treeWeight, classWeight, Fin.sum_univ_succ, sfsKernel,
    blockCountingRightEigen, blockCountingLeftEigen, Nat.choose, Nat.ascFactorial,
    Nat.descFactorial, Nat.factorial, pair_wait]

example : siteDivergence (history 1 zero_lt_one).sizeFn
    (history 3 (by norm_num)).sizeFn 3 ≤ ((2 * Real.exp (-2) : ℝ) : EReal) := by
  rw [← relative_three]
  apply klDiv_siteLaw_le_relativeLength (admissible_sizeFn _ (by decide))
    (admissible_sizeFn _ (by decide)) (by decide) (cut := 1) (by norm_num)
  · intro t ht
    rw [history_size _ _ ht.1, history_size _ _ ht.1]
    simp [show t < 2 by linarith [ht.2]]
  · intro t ht u hu
    rw [history_size _ _ (by linarith), history_size _ _ (by linarith)]
    split_ifs <;> norm_num

example : 0 < relativeFirstWaitLength (history 1 zero_lt_one).sizeFn
    (history 3 (by norm_num)).sizeFn 3 := by
  rw [relative_three]
  positivity

end SFSDivergenceKlDivSiteLawLeRelativeLength
end DomainsTest.Biology.PopulationGenetics.Coalescent
