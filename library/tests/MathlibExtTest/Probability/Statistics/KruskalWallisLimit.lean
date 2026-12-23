/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisLimit
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the permutation-null Kruskal–Wallis limit -/

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics
open WantedExt.Probability.Statistics.KruskalWallisWanted

namespace MathlibExtTest.Probability.Statistics.KruskalWallisLimit

private def groups (m : ℕ) (k : Fin (3 * (m + 1))) : Fin 2 := if k.val < m + 1 then 0 else 1

private lemma sizes (m : ℕ) (i : Fin 2) :
    sampleSize (groups m) i = if i = 0 then m + 1 else 2 * (m + 1) := by
  let cut : Fin (3 * (m + 1)) := ⟨m + 1, by omega⟩
  fin_cases i
  · have e : Finset.univ.filter (fun k => groups m k = 0) = Finset.Iio cut := by
      ext k
      simp [groups, cut, Fin.lt_def]
    simp [sampleSize, e, Fin.card_Iio, cut]
  · have e : Finset.univ.filter (fun k => groups m k = 1) = Finset.Ici cut := by
      ext k
      simp [groups, cut, Fin.le_def]
    simp [sampleSize, e, Fin.card_Ici, cut]
    omega

-- The two groups grow at different rates. The coefficients in the projection cannot be
-- obtained by treating the limiting proportions as equal.
example (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m => KruskalWallis.permAverage (fun π => f (kruskalWallis (groups m) π)))
      atTop (𝓝 (∫ x, f x ∂chiSquareMeasure 1)) := by
  let ν (i : Fin 2) : ℝ := if i = 0 then 1 / 3 else 2 / 3
  apply tendsto_kruskalWallis_chiSquare (C := 2) (by decide) _ groups ν
  · intro i
    dsimp [ν]
    split_ifs <;> norm_num
  · exact tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 3 * (m + 1)) tendsto_id
  · intro i
    apply tendsto_const_nhds.congr
    intro m
    rw [sizes]
    dsimp only [ν]
    split_ifs <;> push_cast <;> field_simp

-- A singleton against a triple: both a tail rank and a middle rank occur. These are
-- exact finite-sample values, not quantiles of the asymptotic distribution.
private def singletonGroup (k : Fin 4) : Fin 2 := if k = 0 then 0 else 1

example : kruskalWallis singletonGroup (Equiv.refl _) = 9 / 5 := by
  have S : sampleSize singletonGroup 0 = 1 ∧ sampleSize singletonGroup 1 = 3 := by decide
  have R : rankSum singletonGroup (Equiv.refl _) 0 = 1 ∧
      rankSum singletonGroup (Equiv.refl _) 1 = 9 := by decide
  norm_num [kruskalWallis, Fin.sum_univ_two, S.1, S.2, R.1, R.2]

example : kruskalWallis singletonGroup (Equiv.swap 0 1) = 1 / 5 := by
  have S : sampleSize singletonGroup 0 = 1 ∧ sampleSize singletonGroup 1 = 3 := by decide
  have R : rankSum singletonGroup (Equiv.swap 0 1) 0 = 2 ∧
      rankSum singletonGroup (Equiv.swap 0 1) 1 = 8 := by decide
  norm_num [kruskalWallis, Fin.sum_univ_two, S.1, S.2, R.1, R.2]

end MathlibExtTest.Probability.Statistics.KruskalWallisLimit
