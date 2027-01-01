/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GeneralizedAdvantage

/-!
# Tests for the exact bias of generalized advantage estimation

* `λ = 0`: the estimate is the first temporal difference, and its mean is
  `A^π(s, a) + e(s) - γ E[e(x₁)]`.
* `λ = 1`: the estimate is the discounted return minus `V(x₀)`, and its mean is
  `A^π(s, a) + e(s)`: the error of `V` at the initial state is the whole bias.
* The pathwise identity for `λ = 1/2` on the constant sequences `r = 1`, `v = 0` with `γ = 1/2`:
  both sides are `4/3`.
* One state and one action, `γ = λ = 1/2` and `V = V^π - 1`: the advantage is `0`, the mean of the
  estimate is `2/3`, and the bound `γ(1 - λ)/(1 - γλ) · max |V^π - V| = 1/3` is attained.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.GeneralizedAdvantageTests

open MeasureTheory Finset
open Cslib.Algorithms.Lean.MarkovDecision.GeneralizedAdvantage
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy stochValue)

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]

-- With `λ = 0` the estimate is the first temporal difference, with mean
-- `A^π(s, a) + e(s) - γ E[e(x₁)]`.
example (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (V : S → ℝ) (s : S) (a : A) :
    (∀ ω, gae M γ 0 V ω = tdError M γ V ω 0) ∧
      ∫ ω, gae M γ 0 V ω ∂pairLaw M hM π s a =
        Simplex.advantage hM hγ0 hγ1 π s a + (stochValue M γ hM hγ0 hγ1 π s - V s) -
          γ * ∫ ω, (stochValue M γ hM hγ0 hγ1 π (ω 1).1 - V (ω 1).1) ∂pairLaw M hM π s a := by
  have hzero : ∀ f : ℕ → ℝ, ∑' l, (γ * 0) ^ l * f l = f 0 := fun f => by
    rw [tsum_eq_single 0 fun l hl => by rw [mul_zero, zero_pow hl, zero_mul]]
    simp
  refine ⟨fun ω => hzero _, ?_⟩
  rw [(integral_gae_eq hM π V hγ0 hγ1 le_rfl zero_le_one).2.1 s a, hzero]
  simp

-- With `λ = 1` the estimate is the discounted return minus `V(x₀)`, with mean `A^π(s, a) + e(s)`.
example (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy S A) (V : S → ℝ) (s : S) (a : A) :
    (∀ ω, gae M γ 1 V ω = ∑' l, γ ^ l * M.reward (ω l).1 (ω l).2 - V (ω 0).1) ∧
      ∫ ω, gae M γ 1 V ω ∂pairLaw M hM π s a =
        Simplex.advantage hM hγ0 hγ1 π s a + (stochValue M γ hM hγ0 hγ1 π s - V s) := by
  refine ⟨fun ω => ?_, ?_⟩
  · set C := ∑ p : S × A, |M.reward p.1 p.2| + ∑ x, |V x|
    have hr : ∀ l, |M.reward (ω l).1 (ω l).2| ≤ C := fun l =>
      (single_le_sum (f := fun p : S × A => |M.reward p.1 p.2|) (fun _ _ => abs_nonneg _)
        (mem_univ (ω l))).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
    have hv : ∀ l, |V (ω l).1| ≤ C := fun l =>
      (single_le_sum (f := fun x => |V x|) (fun _ _ => abs_nonneg _) (mem_univ (ω l).1)).trans
        (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
    have h := (tsum_tdError_eq hγ0 hγ1 (fun l => M.reward (ω l).1 (ω l).2)
      (fun l => V (ω l).1) hr hv).2
    simpa only [gae, tdError, mul_one] using h
  · rw [(integral_gae_eq hM π V hγ0 hγ1 zero_le_one le_rfl).2.1 s a]
    ring

-- The pathwise identity on constant sequences: with `γ = λ = 1/2`, `r = 1` and `v = 0`, the
-- estimate is `∑ (1/4)^l = 4/3`.
example : ∑' l : ℕ, ((1 / 2 : ℝ) * (1 / 2)) ^ l * (1 + 1 / 2 * 0 - 0) = 4 / 3 := by
  norm_num [tsum_geometric_of_lt_one]

-- One state and one action, `γ = λ = 1/2` and `V = V^π - 1`: the advantage is `0`, the mean of
-- the estimate is `2/3`, and the bound `γ(1 - λ)/(1 - γλ) · 1 = 1/3` of the second part of the
-- bias is attained.
example (M : MDP Unit Unit ℝ) (hM : M.Stochastic) (π : StochasticPolicy Unit Unit)
    (hγ0 : (0 : ℝ) ≤ 1 / 2) (hγ1 : (1 / 2 : ℝ) < 1) (V : Unit → ℝ)
    (hV : ∀ x, V x = stochValue M (1 / 2) hM hγ0 hγ1 π x - 1) :
    Simplex.advantage hM hγ0 hγ1 π () () = 0 ∧
      ∫ ω, gae M (1 / 2) (1 / 2) V ω ∂pairLaw M hM π () () = 2 / 3 ∧
      |∫ ω, gae M (1 / 2) (1 / 2) V ω ∂pairLaw M hM π () () -
          Simplex.advantage hM hγ0 hγ1 π () () - (stochValue M (1 / 2) hM hγ0 hγ1 π () - V ())| =
        1 / 2 * (1 - 1 / 2) / (1 - 1 / 2 * (1 / 2)) * 1 := by
  have hA : Simplex.advantage hM hγ0 hγ1 π () () = 0 := by
    have h := Simplex.sum_prob_mul_advantage hM hγ0 hγ1 π ()
    have h1 := π.sum_prob ()
    simp only [Fintype.sum_unique, PUnit.default_eq_unit] at h h1
    rw [h1, one_mul] at h
    exact h
  have hmean := (integral_gae_eq hM π V hγ0 hγ1 (lam := 1 / 2) (by norm_num)
    (by norm_num)).2.2.2.2 1 hV () ()
  refine ⟨hA, ?_, ?_⟩
  · rw [hmean, hA]
    norm_num
  · rw [hmean, hA, hV ()]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.GeneralizedAdvantageTests
