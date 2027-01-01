/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Networks.GolubJacksonWisdom
import MathlibExtTest.Probability.DeMoivreLaplace

/-!
# Consensus tests with independent fair coins

In each network all rows are the same positive probability vector, so consensus takes
one step. The networks reuse the same coin stream, testing independence only within rows.
-/

namespace MathlibExtTest.Probability.Networks.GolubJacksonWisdom

open Filter MeasureTheory ProbabilityTheory
open MathlibExtTest.Probability.DeMoivreLaplace
open WantedExt.Dynamics.GolubJacksonWisdomWanted
open scoped Matrix

private theorem coin_consensus (π : (n : ℕ) → Fin (n + 1) → ℝ)
    (hp : ∀ n i, 0 < π n i) (hs : ∀ n, ∑ i, π n i = 1) :
    TendstoInMeasure fairCoinSpace (fun n ω => π n ⬝ᵥ (fun i => fairCoinSeq i.val ω))
      atTop (fun _ => 1 / 2) ↔ Tendsto (fun n => ⨆ i, π n i) atTop (nhds 0) := by
  let T (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun _ j => π n j
  have hT (n : ℕ) : T n ∈ Matrix.rowStochastic ℝ (Fin (n + 1)) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ j => (hp n j).le, fun _ => hs n⟩
  have hprim (n : ℕ) : (T n).IsPrimitive := by
    refine ⟨fun _ j => (hp n j).le, 1, one_pos, ?_⟩
    rw [pow_one]
    exact fun _ j => hp n j
  have hstat (n : ℕ) : π n ᵥ* T n = π n := by
    funext j
    change ∑ i, π n i * π n j = π n j
    rw [← Finset.sum_mul, hs, one_mul]
  have hm (i : ℕ) : Measurable (fairCoinSeq i) := measurable_coin.comp (measurable_pi_apply i)
  have hb (i : ℕ) : ∀ᵐ ω ∂fairCoinSpace, fairCoinSeq i ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [fairCoinSeq_mem_zero_one i] with ω h
    rcases h with h | h <;> simp [h]
  have hv (i : ℕ) : variance (fairCoinSeq i) fairCoinSpace = 1 / 4 := by
    rw [variance_eq_sub (memLp_of_bounded (hb i) (hm i).aestronglyMeasurable 2)]
    simp only [Pi.pow_apply, integral_sq_eq_integral_of_ae_eq_zero_or_one
      (fairCoinSeq_mem_zero_one i), integral_fairCoinSeq]
    norm_num
  exact degroot_consensus_tendstoInMeasure_iff_max_influence_tendsto_zero fairCoinSpace
    T hT hprim π (fun n i => (hp n i).le) hs hstat (fun _ i => fairCoinSeq i.val)
    (fun _ i => hm i.val) (fun _ => iIndepFun_fairCoinSeq.precomp Fin.val_injective)
    (fun _ i => hb i.val) (1 / 2) (1 / 4) (1 / 4) (fun _ i => integral_fairCoinSeq i.val)
    (by norm_num) (fun _ i => ⟨(hv i.val).ge, (hv i.val).le⟩)

-- Equal influence: the empirical mean converges to the fair-coin mean.
example : TendstoInMeasure fairCoinSpace
    (fun n ω => ∑ i : Fin (n + 1), (1 / (n + 1 : ℝ)) * fairCoinSeq i.val ω)
    atTop (fun _ => 1 / 2) := by
  apply (coin_consensus (fun n _ => 1 / (n + 1 : ℝ)) (by intros; positivity) ?_).mpr
  · simpa only [ciSup_const] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · intro n
    simp [mul_inv_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]

-- Give half the total mass to agent zero and spread the other half uniformly.
example : ¬ TendstoInMeasure fairCoinSpace
    (fun n ω => ∑ i : Fin (n + 1),
      ((if i = 0 then 1 / 2 else 0) + 1 / (n + 1 : ℝ) / 2) * fairCoinSeq i.val ω)
    atTop (fun _ => 1 / 2) := by
  let π (n : ℕ) (i : Fin (n + 1)) :=
    (if i = 0 then 1 / 2 else 0) + 1 / (n + 1 : ℝ) / 2
  have hp (n : ℕ) (i : Fin (n + 1)) : 0 < π n i := by unfold π; split <;> positivity
  have hs (n : ℕ) : ∑ i, π n i = 1 := by
    simp only [π, Finset.sum_add_distrib, ← Finset.sum_div]
    simp [div_self (show (n : ℝ) + 1 ≠ 0 by positivity)]
    norm_num
  intro h
  have hlim := (coin_consensus π hp hs).mp h
  have hhalf : (1 / 2 : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    apply le_ciSup_of_le (Finite.bddAbove_range (π n)) 0
    simp [π]
    positivity
  norm_num at hhalf

end MathlibExtTest.Probability.Networks.GolubJacksonWisdom
