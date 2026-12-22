/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SummaryStatisticNNLS
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-! # Tests for summary-statistic nonnegative least squares -/

namespace DomainsTest.Biology.StatisticalGenetics.SummaryStatisticNNLS

open Matrix WantedExt.Biology.SummaryStatisticNNLSWanted

-- The principal inverse acts on the active subtype, not on a padded singular matrix.
private lemma restricted_identity {r : ℕ} (b : Fin r → ℝ) (A : Finset (Fin r)) (i : Fin r) :
    restrictedWeights 1 b A i = if i ∈ A then b i else 0 := by
  classical
  simp [restrictedWeights, submatrix_one _ Subtype.val_injective]

example {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) (b : Fin r → ℝ) :
    restrictedWeights H b ∅ = 0 := by
  funext i
  simp [restrictedWeights]

-- Two tied minimum ratios must release both boundary coordinates in the same transition.
example : lawsonHansonStep (1 : Matrix (Fin 3) (Fin 3) ℝ) ![-1, -2, 3]
    ⟨![1, 2, 0], Finset.univ, true⟩ ⟨![0, 0, 3 / 2], {2}, true⟩ := by
  classical
  have hz : restrictedWeights 1 ![-1, -2, (3 : ℝ)] Finset.univ = ![-1, -2, 3] := by
    funext i
    simp [restricted_identity]
  simp only [lawsonHansonStep, Bool.true_eq_false, ite_false, hz]
  right
  refine ⟨0, Finset.mem_univ _, by norm_num, ?_, ?_⟩
  · intro k _ hk
    fin_cases k <;> norm_num at *
  · congr 1
    · ext k
      fin_cases k <;> norm_num
    · ext k
      fin_cases k <;> norm_num

-- Four singleton tuning designs have compatible exact moments. The full refit may have
-- a different number of rows; the fitted coefficient is two in this example.
example (Pfull : Matrix (Fin 3) (Fin 1) ℝ) (run : ℕ → ActiveState 1)
    (hrun : lawsonHansonRun 1 (fun _ ↦ 2) run) :
    ∃ T, (run T).weights = fun _ ↦ (2 : ℝ) := by
  have h := summaryStatisticNNLS 1 3 1 (by decide) (fun _ ↦ 1) (by decide)
    (fun _ ↦ 1) (fun _ _ ↦ 2) (fun _ ↦ 1) 1 (fun _ _ ↦ 2) Pfull
    (by simp) (by simp) (by intro s; simp; exact Matrix.PosDef.one)
  obtain ⟨hf, T, _, _, hm⟩ := (h.1 0).2.2.2.2.2 run (by simpa using hrun)
  have hfit := ((h.1 0).2.2.2.2.1 _ (hf T)).mp hm
  have hle := isMinOn_iff.mp hfit (fun _ ↦ 2) (fun _ ↦ by norm_num)
  simp [tuningLoss] at hle
  exact ⟨T, funext fun j ↦ by
    rw [Subsingleton.elim j 0]
    exact (sub_eq_zero.mp hle).symm⟩

-- Unequal split weights average to three; the refit has three rows, not one.
example : ensembleCoefficients !![3; -2; 0] (fun s _ ↦ (![0, 2, 4, 6] : Fin 4 → ℝ) s) =
    ![9, -6, 0] := by
  ext i
  fin_cases i <;> norm_num [ensembleCoefficients, averageWeights, mulVec, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_four, Finset.sum_apply]

end DomainsTest.Biology.StatisticalGenetics.SummaryStatisticNNLS
