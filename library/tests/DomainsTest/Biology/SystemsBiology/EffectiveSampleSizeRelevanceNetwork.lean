/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.EffectiveSampleSizeRelevanceNetwork
import Domains.Biology.StatisticalGenetics.LDScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Probability.Statistics.GaussianGraphicalModel

/-! # Tests for effective-sample-size adjusted relevance networks -/

namespace DomainsTest.Biology.SystemsBiology.EffectiveSampleSizeRelevanceNetwork

open WantedExt.Biology.EffectiveSampleSizeRelevanceNetworkWanted
open WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted
  (DoublyStandardized nEff chatSq)
open MathlibExt.Biology.StatisticalGenetics.LDScore (IsStandardized)
open MathlibExt.Probability.Statistics.GaussianGraphicalModel (sampleCov)
open MathlibExt.Probability.Statistics.MultipleTesting (bhRejections)

-- The adjusted network is the general network for the gene-pair p-values.
example (p n : ℕ) (X : Matrix (Fin p) (Fin n) ℝ) (hX : DoublyStandardized X) (hEff : 3 < nEff X)
    (TF : Finset (Fin p)) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (effectiveSampleSizeAdjustedRelevanceNetwork p n X hX hEff TF q hq₀ hq₁).1 =
      bhRelevanceNetwork TF q (genePairPValue X hEff) :=
  rfl

-- Edges start at a transcription factor.
example {p : ℕ} (TF : Finset (Fin p)) (q : ℝ) (P : GenePair p → ℝ) (i j : Fin p)
    (h : (i, j) ∈ bhRelevanceNetwork TF q P) : i ∈ TF :=
  ((mem_bhRelevanceNetwork TF q P i j).1 h).1

-- There are no self-edges.
example {p : ℕ} (TF : Finset (Fin p)) (q : ℝ) (P : GenePair p → ℝ) (i : Fin p) :
    (i, i) ∉ bhRelevanceNetwork TF q P := by
  rw [mem_bhRelevanceNetwork]
  rintro ⟨-, k, -, hk⟩
  have hlt := ((Fintype.equivFin (GenePair p)).symm k).2
  rcases hk with hk | hk <;> rw [hk] at hlt <;> exact lt_irrefl _ hlt

-- Outside the level bounds of the adjusted network: at the level `2`, a gene pair whose value is
-- `0` is rejected, so the pair `{0, 1}` gives the edge from the transcription factor `0`.
example (P : GenePair 2 → ℝ) (hP : P ⟨(0, 1), by decide⟩ = 0) :
    ((0 : Fin 2), (1 : Fin 2)) ∈ bhRelevanceNetwork {0} 2 P := by
  rw [mem_bhRelevanceNetwork]
  refine ⟨Finset.mem_singleton_self 0, Fintype.equivFin (GenePair 2) ⟨(0, 1), by decide⟩, ?_, ?_⟩
  · simp only [bhRejections, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      hP]
    positivity
  · left
    simp

/-! ### The hypotheses of the adjusted network can hold -/

-- The `5 × 5` matrix with `2` on the diagonal and `-1/2` off it: every row and column has sum `0`
-- and sum of squares `5`, and every off-diagonal correlation is `-1/4`.
private noncomputable def X5 : Matrix (Fin 5) (Fin 5) ℝ := fun i j => if i = j then 2 else -1 / 2

private theorem X5_doublyStandardized : DoublyStandardized X5 := by
  refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    fin_cases k <;> simp [X5, Matrix.transpose_apply, Fin.sum_univ_five] <;> norm_num

private theorem sampleCov_X5 (a b : Fin 5) (hab : a ≠ b) :
    sampleCov (fun i j => X5 i j) a b = -1 / 4 := by
  simp only [sampleCov, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_five]
  fin_cases a <;> fin_cases b <;>
    simp_all [X5, Matrix.add_apply, Matrix.vecMulVec_apply] <;> norm_num

private theorem chatSq_X5 : chatSq X5 = 1 / 16 := by
  unfold chatSq
  rw [Finset.sum_congr rfl fun x hx => by
    rw [sampleCov_X5 x.1 x.2 (Finset.mem_offDiag.1 hx).2.2]]
  simp [Finset.offDiag_card]
  norm_num

private theorem nEff_X5 : nEff X5 = 4 := by
  rw [nEff, chatSq_X5]
  norm_num

-- With the matrix `X5`, whose effective number of experiments is `4`, every hypothesis holds, and
-- without transcription factors the network is empty.
example : (effectiveSampleSizeAdjustedRelevanceNetwork 5 5 X5 X5_doublyStandardized
    (by rw [nEff_X5]; norm_num) ∅ (1 / 10) (by norm_num) (by norm_num)).1 = ∅ := by
  ext ⟨i, j⟩
  simp [effectiveSampleSizeAdjustedRelevanceNetwork, mem_bhRelevanceNetwork]

end DomainsTest.Biology.SystemsBiology.EffectiveSampleSizeRelevanceNetwork
