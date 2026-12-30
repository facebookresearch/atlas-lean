/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RankRewards
import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for rank rewards

* `winRate_eq_preferenceAgainst`: for a probability mass function, the win rate is the preference
  for the answer against the law, with the preference given by the credits.
* `one_answer`: with one answer the win rate is `1/2`, the mean update vanishes, and the
  constant law solves the flow.
* `equal_scores`: with two answers of equal score the win rates are `1/2` and every positive
  constant law solves the flow.
* `two_scores_flow`: with two answers of scores `0` and `1`, the law `(1 - σ t, σ t)` with
  `σ t = 1/(1 + e^{-t/2})` solves the flow; this proves every hypothesis of the second theorem,
  whose odds formula then gives `σ t / (1 - σ t) = e^{t/2}`, and the better answer tends to
  probability `1`.
* `logit_flow`: logits that move along `W - 1/2` give softmax laws that solve the flow.
* `same_order`: the scores `0, 1/200, 1` and `0, 1, 2` give the same win rates and rank rewards.
* `log_softmax_gradient`: the gradient of `log π(y)` for softmax logits is `e_y - π`, so the
  estimate of the first theorem is the policy-gradient estimate.
* `example_logits`: the logits `log π` of the third theorem.
-/

open Finset Filter Topology MathlibExt.Probability.FiniteProbability
  Cslib.MachineLearning.RankRewards

namespace CSLibExtTest.MachineLearning.RankRewards

theorem winRate_eq_preferenceAgainst {Y : Type*} [Fintype Y] (r : Y → ℝ) (μ : PMF Y) (a : Y) :
    winRate r (fun y => (μ y).toReal) a =
      Cslib.MachineLearning.PreferenceGame.preferenceAgainst (credit r) μ a := rfl

theorem one_answer :
    winRate (fun _ : Unit => (0 : ℝ)) (fun _ => 1) () = 1 / 2 ∧
    expectation (fun _ : Fin 2 → Unit => ∏ _m : Fin 2, (1 : ℝ))
      (fun y => (∑ i, rankReward (fun _ : Unit => (0 : ℝ)) y i *
        ((if y i = () then 1 else 0) - 1)) / ((2 : ℕ) : ℝ)) = 0 ∧
    Tendsto (fun t : ℝ => ∑ k ∈ univ.filter
      (fun k : Unit => ∀ j, (fun _ : Unit => (0 : ℝ)) j ≤ (fun _ : Unit => (0 : ℝ)) k),
        (fun _ : ℝ => fun _ : Unit => (1 : ℝ)) t k) atTop (𝓝 1) := by
  have hW : winRate (fun _ : Unit => (0 : ℝ)) (fun _ => 1) () = 1 / 2 := by
    simp [winRate, credit]
  have h1 := (mean_rank_update (fun _ : Unit => (0 : ℝ)) (π := fun _ => 1) (by simp)).1
    (K := 2) le_rfl ()
  rw [hW] at h1
  refine ⟨hW, h1.trans (by norm_num), ?_⟩
  exact (rank_flow (fun _ : Unit => (0 : ℝ)) (π := fun _ _ => 1) (fun _ _ => one_pos)
    (fun _ => by simp) (fun t k => by
      rw [show k = () from rfl, hW]
      simpa using hasDerivAt_const t (1 : ℝ))).2.2.2.2

theorem equal_scores (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a : Fin 2) :
    winRate (fun _ : Fin 2 => (0 : ℝ)) ![p, 1 - p] a = 1 / 2 ∧
    ∀ t : ℝ, ((fun _ : ℝ => ![p, 1 - p]) t a / (fun _ : ℝ => ![p, 1 - p]) t 1) =
      ![p, 1 - p] a / ![p, 1 - p] 1 := by
  have hW : ∀ q : Fin 2 → ℝ, ∑ k, q k = 1 → ∀ a, winRate (fun _ : Fin 2 => (0 : ℝ)) q a = 1 / 2 :=
    fun q hq a => by
      simp only [winRate, credit, lt_irrefl, ↓reduceIte]
      rw [← sum_mul, hq, one_mul]
  have hsum : ∑ k, ![p, 1 - p] k = 1 := by simp [Fin.sum_univ_two]
  refine ⟨hW _ hsum a, ?_⟩
  have hpos : ∀ k, 0 < ![p, 1 - p] k := fun k => by fin_cases k <;> simp [hp0, hp1]
  exact (rank_flow (fun _ : Fin 2 => (0 : ℝ)) (π := fun _ => ![p, 1 - p]) (fun _ => hpos)
    (fun _ => hsum) (fun t k => by
      rw [hW _ hsum k, show (1 : ℝ) / 2 - 1 / 2 = 0 by norm_num, mul_zero]
      exact hasDerivAt_const t _)).2.1 a 1 rfl

-- The solution of the logistic equation `σ' = σ (1 - σ) / 2` with `σ 0 = 1/2`.
noncomputable def σ (t : ℝ) : ℝ := (1 + Real.exp (-(t / 2)))⁻¹

theorem σ_pos (t : ℝ) : 0 < σ t := by unfold σ; positivity

theorem σ_lt_one (t : ℝ) : σ t < 1 := by
  unfold σ
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-(t / 2))]

theorem hasDerivAt_σ (t : ℝ) : HasDerivAt σ (σ t * (1 - σ t) / 2) t := by
  have he : HasDerivAt (fun s : ℝ => 1 + Real.exp (-(s / 2)))
      (Real.exp (-(t / 2)) * -(1 / 2)) t :=
    (((hasDerivAt_id t).div_const 2).neg.exp).const_add 1
  have h := he.inv (by positivity)
  convert h using 1
  · funext s
    rfl
  · unfold σ
    field_simp
    ring

theorem two_scores_flow :
    (∀ t k, HasDerivAt (fun s => ![1 - σ s, σ s] k)
      (![1 - σ t, σ t] k * (winRate ![0, 1] ![1 - σ t, σ t] k - 1 / 2)) t) ∧
    (∀ t, σ t / (1 - σ t) = Real.exp (t / 2)) ∧
    Tendsto σ atTop (𝓝 1) := by
  have hW : ∀ t k, winRate ![0, 1] ![1 - σ t, σ t] k = ![(1 - σ t) / 2, 1 - σ t / 2] k := by
    intro t k
    fin_cases k <;> norm_num [winRate, credit, Fin.sum_univ_two] <;> ring
  have hd : ∀ t k, HasDerivAt (fun s => ![1 - σ s, σ s] k)
      (![1 - σ t, σ t] k * (winRate ![0, 1] ![1 - σ t, σ t] k - 1 / 2)) t := by
    intro t k
    rw [hW]
    fin_cases k
    · convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_σ t) using 1
      · ext s
        simp
      · simp
        ring
    · convert hasDerivAt_σ t using 1
      · ext s
        simp
      · simp
        ring
  have hpos : ∀ t k, 0 < ![1 - σ t, σ t] k := fun t k => by
    fin_cases k <;> simp [σ_pos, σ_lt_one]
  have hsum : ∀ t, ∑ k, ![1 - σ t, σ t] k = 1 := fun t => by simp [Fin.sum_univ_two]
  have hflow := rank_flow ![0, 1] (π := fun t => ![1 - σ t, σ t]) hpos hsum hd
  refine ⟨hd, fun t => ?_, ?_⟩
  · have h := hflow.1 1 ⟨1, by simp⟩ ⟨0, by simp⟩ t
    have hA : univ.filter (fun k : Fin 2 => (1 : ℝ) ≤ ![0, 1] k) = {1} := by
      ext k
      fin_cases k <;> simp
    have hσ0 : σ 0 = 1 / 2 := by norm_num [σ]
    simp only [hA, sum_singleton, Matrix.cons_val_one, Matrix.cons_val_zero, hσ0] at h
    rw [h]
    norm_num
  · refine hflow.2.2.2.2.congr fun t => ?_
    simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two]

theorem logit_flow {Y : Type*} [Fintype Y] [Nonempty Y] (r : Y → ℝ) {θ : ℝ → Y → ℝ}
    (hθ : ∀ t, HasDerivAt θ (fun k => winRate r (Real.softmax (θ t)) k - 1 / 2) t) (t : ℝ)
    (k : Y) :
    HasDerivAt (fun s => Real.softmax (θ s) k)
      (Real.softmax (θ t) k * (winRate r (Real.softmax (θ t)) k - 1 / 2)) t := by
  classical
  have h := (Real.hasFDerivAt_softmax_apply (θ t) k).comp_hasDerivAt t (hθ t)
  have hzero : (fun k => winRate r (Real.softmax (θ t)) k - 1 / 2) ⬝ᵥ Real.softmax (θ t) = 0 := by
    have := (mean_rank_update r (Real.sum_softmax (θ t))).2.2.1
    have e : ∀ i, (winRate r (Real.softmax (θ t)) i - 1 / 2) * Real.softmax (θ t) i =
        Real.softmax (θ t) i * winRate r (Real.softmax (θ t)) i - Real.softmax (θ t) i * (1 / 2) :=
      fun i => by ring
    simp only [dotProduct, e, sum_sub_distrib]
    rw [← sum_mul, Real.sum_softmax, this]
    norm_num
  convert h using 1
  · rfl
  · change _ = Real.softmax (θ t) k * ((winRate r (Real.softmax (θ t)) k - 1 / 2) -
      Real.dotL (Real.softmax (θ t)) fun k => winRate r (Real.softmax (θ t)) k - 1 / 2)
    rw [Real.dotL_apply, hzero]
    ring

theorem same_order (π : Fin 3 → ℝ) (a : Fin 3) {K : ℕ} (y : Fin K → Fin 3) (i : Fin K) :
    winRate ![0, 1 / 200, 1] π a = winRate ![0, 1, 2] π a ∧
    rankReward ![0, 1 / 200, 1] y i = rankReward ![0, 1, 2] y i := by
  have h : ∀ a b : Fin 3, credit ![0, 1 / 200, 1] a b = credit ![0, 1, 2] a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [credit]
  exact ⟨by simp only [winRate, h], by simp only [rankReward, h]⟩

theorem log_softmax_gradient {Y : Type*} [Fintype Y] [Nonempty Y] (z : Y → ℝ) (y : Y) :
    HasFDerivAt (fun w => Real.log (Real.softmax w y))
      (ContinuousLinearMap.proj y - Real.dotL (Real.softmax z)) z := by
  have h := (Real.hasFDerivAt_softmax_apply z y).log (Real.softmax_pos z y).ne'
  convert h using 1
  rw [smul_smul, inv_mul_cancel₀ (Real.softmax_pos z y).ne', one_smul]

theorem example_logits :
    Real.softmax (fun k => Real.log (![1 / 5, 3 / 4, 1 / 20] k)) = ![1 / 5, 3 / 4, 1 / 20] ∧
    HasDerivAt (fun s : ℝ => ∑ k, Real.softmax ((fun k => Real.log (![1 / 5, 3 / 4, 1 / 20] k)) +
      s • (![-2 / 25, 9 / 160, 19 / 800] : Fin 3 → ℝ)) k * ![0, 1 / 200, 1] k)
      (-467 / 6400000) 0 := by
  have h : Real.softmax (fun k => Real.log (![1 / 5, 3 / 4, 1 / 20] k)) =
      ![1 / 5, 3 / 4, 1 / 20] := by
    have hpos : ∀ k, 0 < (![1 / 5, 3 / 4, 1 / 20] : Fin 3 → ℝ) k := fun k => by
      fin_cases k <;> norm_num
    funext k
    simp only [Real.softmax, Real.exp_log (hpos _)]
    rw [show ∑ j, (![1 / 5, 3 / 4, 1 / 20] : Fin 3 → ℝ) j = 1 by
      simp [Fin.sum_univ_three]; norm_num, div_one]
  exact ⟨h, (plain_gradient_example h).2.2.1⟩

end CSLibExtTest.MachineLearning.RankRewards
