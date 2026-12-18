/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.MechanismEquivalence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests for mechanism equivalence under directed search

* The urn-ball meeting technology, with the Poisson probabilities
  `P_n(λ) = e^{-λ} λ^n / n!` and `Q_n(λ) = e^{-λ} λ^{n-1} / (n-1)!` for `n ≥ 1` (so `Q_0 = 0`),
  is a meeting technology: every condition is proved, the stochastic dominance condition from
  `∑_{n ≤ N} P_n'(λ) = -P_N(λ)`.
* A posted price `p` (the seller sells at `p` to one of the buyers she meets) and the second-price
  auction without reserve (one buyer pays `0`, two or more pay their common value `1`) are
  full-trade mechanisms.
* Under the urn-ball technology, the identity gives the auction's revenue
  `1 - e^{-λ} - λ e^{-λ}` from the buyers' payoff `e^{-λ}`, and gives the buyers' payoff under a
  posted price `p ∈ [0, 1]` from its revenue `p (1 - e^{-λ})`: `λ U = (1 - p)(1 - e^{-λ})`. The
  posted price `p = 1 - λ e^{-λ} / (1 - e^{-λ})` gives buyers the auction's payoff `e^{-λ}`, so
  it gives the seller the auction's revenue.
* The mechanism that never trades has seller payoff `0 ≠ 1 - e^{-λ}`, so the identity needs full
  trade.
-/

open Set Finset MathlibExt.Economics.MechanismEquivalence

namespace DomainsTest.Economics.MechanismEquivalence

/-- The Poisson probability `e^{-ℓ} ℓ^n / n!`. -/
noncomputable def poissonP (n : ℕ) (ℓ : ℝ) : ℝ := Real.exp (-ℓ) * ℓ ^ n / n.factorial

theorem poissonP_zero (ℓ : ℝ) : poissonP 0 ℓ = Real.exp (-ℓ) := by
  simp [poissonP]

theorem poissonP_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (n : ℕ) : 0 ≤ poissonP n ℓ := by
  unfold poissonP
  positivity

theorem hasSum_poissonP {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : HasSum (fun n => poissonP n ℓ) 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure ⟨ℓ, hℓ⟩
  exact h

theorem hasDerivAt_poissonP_zero (ℓ : ℝ) : HasDerivAt (poissonP 0) (-poissonP 0 ℓ) ℓ := by
  rw [show poissonP 0 = fun x => Real.exp (-x) from funext poissonP_zero]
  simpa using (hasDerivAt_neg ℓ).exp

theorem hasDerivAt_poissonP_succ (n : ℕ) (ℓ : ℝ) :
    HasDerivAt (poissonP (n + 1)) (poissonP n ℓ - poissonP (n + 1) ℓ) ℓ := by
  have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-ℓ)) ℓ := by
    simpa using (hasDerivAt_neg ℓ).exp
  have h2 : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * ℓ ^ n) ℓ := by
    simpa using hasDerivAt_pow (n + 1) ℓ
  have h3 := (h1.mul h2).div_const ((n + 1).factorial : ℝ)
  convert h3 using 1
  · funext x
    simp only [poissonP, Pi.mul_apply]
  · unfold poissonP
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem differentiable_poissonP (n : ℕ) : Differentiable ℝ (poissonP n) := by
  intro ℓ
  cases n with
  | zero => exact (hasDerivAt_poissonP_zero ℓ).differentiableAt
  | succ n => exact (hasDerivAt_poissonP_succ n ℓ).differentiableAt

theorem sum_deriv_poissonP (ℓ : ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), deriv (poissonP n) ℓ = -poissonP N ℓ := by
  induction N with
  | zero => simp [(hasDerivAt_poissonP_zero ℓ).deriv]
  | succ N ih =>
    rw [sum_range_succ, ih, (hasDerivAt_poissonP_succ N ℓ).deriv]
    ring

/-- The probability `e^{-ℓ} ℓ^{n-1} / (n-1)!` for `n ≥ 1`, and `0` for `n = 0`. -/
noncomputable def poissonQ (n : ℕ) (ℓ : ℝ) : ℝ := if n = 0 then 0 else poissonP (n - 1) ℓ

/-- The urn-ball meeting technology. -/
noncomputable def poisson : MeetingTechnology where
  P := poissonP
  Q := poissonQ
  P_nonneg ℓ hℓ n := poissonP_nonneg hℓ.le n
  hasSum_P ℓ hℓ := hasSum_poissonP hℓ.le
  Q_nonneg ℓ hℓ n := by
    unfold poissonQ
    split_ifs
    exacts [le_rfl, poissonP_nonneg hℓ.le _]
  hasSum_Q ℓ hℓ := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [poissonQ] using hasSum_poissonP hℓ.le
  consistency ℓ hℓ n hn := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [poissonQ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, poissonP]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  P_zero_mem ℓ hℓ := by
    rw [poissonP_zero]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  differentiableOn_P n := (differentiable_poissonP n).differentiableOn
  differentiableOn_deriv_P n := by
    cases n with
    | zero =>
      rw [show deriv (poissonP 0) = fun ℓ => -poissonP 0 ℓ from
        funext fun ℓ => (hasDerivAt_poissonP_zero ℓ).deriv]
      exact (differentiable_poissonP 0).neg.differentiableOn
    | succ n =>
      rw [show deriv (poissonP (n + 1)) = fun ℓ => poissonP n ℓ - poissonP (n + 1) ℓ from
        funext fun ℓ => (hasDerivAt_poissonP_succ n ℓ).deriv]
      exact ((differentiable_poissonP n).sub (differentiable_poissonP (n + 1))).differentiableOn
  deriv_P_zero_neg ℓ hℓ := by
    rw [(hasDerivAt_poissonP_zero ℓ).deriv, poissonP_zero]
    exact neg_neg_of_pos (Real.exp_pos _)
  sum_deriv_P_nonpos ℓ hℓ N := by
    rw [sum_deriv_poissonP]
    exact neg_nonpos.mpr (poissonP_nonneg hℓ.le N)
  strictConvexOn_P_zero := by
    rw [show poissonP 0 = fun x => Real.exp (-x) from funext poissonP_zero]
    refine ⟨convex_Ioi 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have h := strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) (neg_injective.ne hxy) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    convert h using 2
    ring

theorem poisson_P_zero (ℓ : ℝ) : poisson.P 0 ℓ = Real.exp (-ℓ) :=
  poissonP_zero ℓ

/-- The posted price `p`: the seller sells at `p` to one of the buyers she meets. -/
noncomputable def postedPrice (p : ℝ) : Mechanism where
  seller _ := p
  buyer n := (1 - p) / n
  feasible n hn := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h : (n : ℝ) * ((1 - p) / n) = 1 - p := by field_simp
    linarith

theorem postedPrice_isFullTrade (p : ℝ) : (postedPrice p).IsFullTrade := by
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (n : ℝ) * ((1 - p) / n) = 1 - p := by field_simp
  change p + (n : ℝ) * ((1 - p) / n) = 1
  linarith

/-- The second-price auction without reserve: one buyer pays `0`, two or more pay `1`. -/
def secondPriceAuction : Mechanism where
  seller n := if n = 1 then 0 else 1
  buyer n := if n = 1 then 1 else 0
  feasible n hn := by
    split_ifs with h
    · subst h
      norm_num
    · norm_num

theorem secondPriceAuction_isFullTrade : secondPriceAuction.IsFullTrade := by
  intro n hn
  change (if n = 1 then (0 : ℝ) else 1) + n * (if n = 1 then 1 else 0) = 1
  split_ifs with h
  · subst h
    norm_num
  · norm_num

/-- The mechanism that never trades. -/
def noTrade : Mechanism where
  seller _ := 0
  buyer _ := 0
  feasible _ _ := by norm_num

theorem buyerPayoff_secondPriceAuction (ℓ : ℝ) :
    poisson.buyerPayoff secondPriceAuction ℓ = Real.exp (-ℓ) := by
  rw [MeetingTechnology.buyerPayoff, tsum_eq_single 0 fun n hn => by simp [secondPriceAuction, hn]]
  simp [poisson, poissonQ, secondPriceAuction, poissonP_zero]

theorem summable_secondPriceAuction (ℓ : ℝ) :
    Summable fun n : ℕ => poisson.Q (n + 1) ℓ * secondPriceAuction.buyer (n + 1) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [secondPriceAuction, hn]

theorem sellerPayoff_secondPriceAuction {ℓ : ℝ} (hℓ : 0 < ℓ) :
    poisson.sellerPayoff secondPriceAuction ℓ = 1 - Real.exp (-ℓ) - ℓ * Real.exp (-ℓ) := by
  rw [(poisson.sellerPayoff_eq_of_isFullTrade hℓ).1 _ secondPriceAuction_isFullTrade
    (summable_secondPriceAuction ℓ), buyerPayoff_secondPriceAuction, poisson_P_zero]

example {ℓ : ℝ} (hℓ : 0 < ℓ) :
    poisson.sellerPayoff secondPriceAuction ℓ = 1 - Real.exp (-ℓ) - ℓ * Real.exp (-ℓ) :=
  sellerPayoff_secondPriceAuction hℓ

theorem summable_postedPrice {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp1 : p ≤ 1) :
    Summable fun n : ℕ => poisson.Q (n + 1) ℓ * (postedPrice p).buyer (n + 1) := by
  have hQ : Summable fun n : ℕ => poisson.Q (n + 1) ℓ :=
    ((hasSum_nat_add_iff' 1).mpr (poisson.hasSum_Q ℓ hℓ)).summable
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hQ.mul_right (1 - p))
  · exact mul_nonneg (poisson.Q_nonneg ℓ hℓ _) (div_nonneg (by linarith) (by positivity))
  · refine mul_le_mul_of_nonneg_left ?_ (poisson.Q_nonneg ℓ hℓ _)
    exact div_le_self (by linarith) (by norm_cast; omega)

theorem sellerPayoff_postedPrice {ℓ : ℝ} (hℓ : 0 < ℓ) (p : ℝ) :
    poisson.sellerPayoff (postedPrice p) ℓ = p * (1 - Real.exp (-ℓ)) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (poisson.hasSum_P ℓ hℓ)).mul_left p
  rw [sum_range_one] at h
  change ∑' n : ℕ, poisson.P (n + 1) ℓ * p = _
  simp_rw [mul_comm _ p]
  rw [h.tsum_eq, poisson_P_zero]

theorem buyerPayoff_postedPrice {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp1 : p ≤ 1) :
    ℓ * poisson.buyerPayoff (postedPrice p) ℓ = (1 - p) * (1 - Real.exp (-ℓ)) := by
  have key := (poisson.sellerPayoff_eq_of_isFullTrade hℓ).1 _ (postedPrice_isFullTrade p)
    (summable_postedPrice hℓ hp1)
  rw [sellerPayoff_postedPrice hℓ, poisson_P_zero] at key
  linarith

example {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp1 : p ≤ 1) :
    ℓ * poisson.buyerPayoff (postedPrice p) ℓ = (1 - p) * (1 - Real.exp (-ℓ)) :=
  buyerPayoff_postedPrice hℓ hp1

example {ℓ : ℝ} (hℓ : 0 < ℓ) :
    poisson.sellerPayoff (postedPrice (1 - ℓ * Real.exp (-ℓ) / (1 - Real.exp (-ℓ)))) ℓ =
      poisson.sellerPayoff secondPriceAuction ℓ := by
  have hE : Real.exp (-ℓ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-ℓ) := by linarith
  set p := 1 - ℓ * Real.exp (-ℓ) / (1 - Real.exp (-ℓ)) with hp
  have hp1 : p ≤ 1 := by
    have : 0 ≤ ℓ * Real.exp (-ℓ) / (1 - Real.exp (-ℓ)) := by positivity
    linarith
  have hU : poisson.buyerPayoff (postedPrice p) ℓ = poisson.buyerPayoff secondPriceAuction ℓ := by
    rw [buyerPayoff_secondPriceAuction]
    have h := buyerPayoff_postedPrice hℓ hp1
    have h1p : (1 - p) * (1 - Real.exp (-ℓ)) = ℓ * Real.exp (-ℓ) := by
      rw [hp]
      field_simp
      ring
    rw [h1p] at h
    exact mul_left_cancel₀ hℓ.ne' h
  exact (poisson.sellerPayoff_eq_of_isFullTrade hℓ).2 _ _ secondPriceAuction_isFullTrade
    (postedPrice_isFullTrade p) (summable_secondPriceAuction ℓ) (summable_postedPrice hℓ hp1) hU

example {ℓ : ℝ} (hℓ : 0 < ℓ) :
    poisson.sellerPayoff noTrade ℓ ≠ 1 - poisson.P 0 ℓ - ℓ * poisson.buyerPayoff noTrade ℓ := by
  have hs : poisson.sellerPayoff noTrade ℓ = 0 := by
    simp [MeetingTechnology.sellerPayoff, noTrade]
  have hb : poisson.buyerPayoff noTrade ℓ = 0 := by
    simp [MeetingTechnology.buyerPayoff, noTrade]
  rw [hs, hb]
  have h : poisson.P 0 ℓ < 1 := (poisson.P_zero_mem ℓ hℓ).2
  intro h'
  linarith

end DomainsTest.Economics.MechanismEquivalence
