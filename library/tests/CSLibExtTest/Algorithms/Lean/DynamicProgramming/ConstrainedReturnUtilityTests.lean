/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConstrainedReturnUtility
import CSLibExt.Algorithms.Lean.MDP.EpsilonHorizon
import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for constrained expected utilities of the return

The return form of the duality theorem, and two exact examples on a one-state process with
actions `true` (reward `1`) and `false` (reward `0`) over one step. In the first, the expected
return must be at most `1/2`: every deterministic policy is infeasible or has expected return
`0`, the optimal value is `1/2`, the multiplier is forced to be `1`, and the optimal mixture uses
both deterministic policies. In the second, the constraint asks the expected utility `-x²` of
the return to be nonnegative: no policy is strictly feasible, and multipliers still exist.
-/

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.ConstrainedUtility

open HistoryPolicy

-- The return form: with `F h = f (c + R h)` and `G i h = g i (c + R h)`, where `R h` is the
-- discounted return of the history `h`, the multipliers turn the constrained problem into the
-- unconstrained problems with utility `f + ∑ i, λ i * g i` of the return.
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}
    (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S) (N : ℕ) (γ c : ℝ) {m : ℕ} (f : ℝ → ℝ)
    (g : Fin m → ℝ → ℝ) (b : Fin m → ℝ)
    (hfeas : ∃ π : HistoryPolicy available, ∀ i,
      b i ≤ ∑ h, (law M hM π s₀ N h).toReal * g i (c + History.discountedReturn M γ N h)) :
    ∃ (π : HistoryPolicy available) (lam : Fin m → ℝ),
      (∀ i, b i ≤ ∑ h, (law M hM π s₀ N h).toReal * g i (c + History.discountedReturn M γ N h)) ∧
      (∀ i, 0 ≤ lam i) ∧
      (∀ π' : HistoryPolicy available,
        (∀ i, b i ≤
          ∑ h, (law M hM π' s₀ N h).toReal * g i (c + History.discountedReturn M γ N h)) →
        ∑ h, (law M hM π' s₀ N h).toReal * f (c + History.discountedReturn M γ N h) ≤
          ∑ h, (law M hM π s₀ N h).toReal * f (c + History.discountedReturn M γ N h)) ∧
      ∀ π' : HistoryPolicy available,
        ∑ h, (law M hM π' s₀ N h).toReal * (fun x => f x + ∑ i, lam i * g i x)
            (c + History.discountedReturn M γ N h) - ∑ i, lam i * b i ≤
          ∑ h, (law M hM π s₀ N h).toReal * f (c + History.discountedReturn M γ N h) := by
  obtain ⟨π, lam, hπ, hlam, hopt, hlag, -⟩ := constrained_utility_duality M hM s₀ N
    (fun h => f (c + History.discountedReturn M γ N h))
    (fun i h => g i (c + History.discountedReturn M γ N h)) b hfeas
  exact ⟨π, lam, hπ, hlam, hopt, hlag⟩

/-- One state; action `true` pays `1`, action `false` pays `0`. -/
private def toy : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

private theorem toy_stochastic : toy.Stochastic := by
  constructor
  · intro s a s'
    simp [toy]
  · intro s a
    simp [toy]

-- The policies of `toy`, which may play both actions.
private abbrev Pol := HistoryPolicy fun _ : Unit => (Set.univ : Set Bool)

-- Over one step of `toy`, an expectation weighs the history ending with action `a` by the
-- probability of `a`.
private theorem toy_expect (π : Pol) (φ : History Unit Bool 1 → ℝ) :
    ∑ h, (law toy toy_stochastic π () 1 h).toReal * φ h =
      (π.actionLaw 0 () true).toReal * φ ((), true, ()) +
        (π.actionLaw 0 () false).toReal * φ ((), false, ()) := by
  have h0 : (law toy toy_stochastic π () 0 ()).toReal = 1 := by
    rw [law_toReal_apply]
    simp [weight, factors, History.origin]
  have h1 : ∀ a, (law toy toy_stochastic π () 1 ((), a, ())).toReal =
      (π.actionLaw 0 () a).toReal := fun a => by
    rw [law_toReal_apply_succ, h0]
    simp [toy]
  change ∑ p : Unit × (Bool × Unit), (law toy toy_stochastic π () 1 p).toReal * φ p = _
  simp [Fintype.sum_prod_type, h1]

-- The return over one step, with discount `1`.
private noncomputable def ret (h : History Unit Bool 1) : ℝ := History.discountedReturn toy 1 1 h

private theorem expect_ret (π : Pol) :
    ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h = (π.actionLaw 0 () true).toReal := by
  rw [toy_expect]
  simp [ret, History.discountedReturn, toy, History.last]

private theorem expect_neg_ret (π : Pol) :
    ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h = -(π.actionLaw 0 () true).toReal := by
  rw [← expect_ret, ← sum_neg_distrib]
  exact sum_congr rfl fun h _ => mul_neg _ _

-- The deterministic policy that always plays `a`.
private noncomputable def always (a : Bool) : Pol := ofStationary fun _ => a

private theorem always_toReal (a b : Bool) :
    ((always a).actionLaw 0 () b).toReal = if b = a then 1 else 0 := by
  simp only [always, ofStationary_actionLaw, PMF.pure_apply]
  split_ifs <;> simp

-- The policy that plays each action with probability `1/2`.
private noncomputable def coin : Pol where
  actionLaw _ _ := PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

private theorem coin_toReal (a : Bool) : (coin.actionLaw 0 () a).toReal = 1 / 2 := by
  simp only [coin, PMF.ofFintype_apply]
  norm_num

-- The constraint `-1/2 ≤ E(-R)` asks the expected return to be at most `1/2`. Every
-- deterministic policy is infeasible or has expected return `0`, below that of `coin`.
example : ∑ h, (law toy toy_stochastic (always true) () 1 h).toReal * -ret h < -1 / 2 ∧
    ∑ h, (law toy toy_stochastic (always false) () 1 h).toReal * ret h <
      ∑ h, (law toy toy_stochastic coin () 1 h).toReal * ret h ∧
    -1 / 2 ≤ ∑ h, (law toy toy_stochastic coin () 1 h).toReal * -ret h := by
  rw [expect_neg_ret, expect_ret, expect_ret, expect_neg_ret, coin_toReal, always_toReal,
    always_toReal]
  norm_num

-- Whatever `constrained_utility_duality` returns for this problem, the optimal value is `1/2`
-- and the multiplier is `1`.
private theorem forced (π : Pol) (lam : Fin 1 → ℝ)
    (hπ : ∀ _ : Fin 1, -1 / 2 ≤ ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h)
    (hopt : ∀ π' : Pol, (∀ _ : Fin 1,
        -1 / 2 ≤ ∑ h, (law toy toy_stochastic π' () 1 h).toReal * -ret h) →
      ∑ h, (law toy toy_stochastic π' () 1 h).toReal * ret h ≤
        ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h)
    (hlag : ∀ π' : Pol,
      ∑ h, (law toy toy_stochastic π' () 1 h).toReal * (ret h + ∑ i, lam i * -ret h) -
          ∑ i, lam i * (-1 / 2) ≤ ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h) :
    ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h = 1 / 2 ∧ lam 0 = 1 := by
  have h1 := hπ 0
  have h2 := hopt coin fun _ => by
    rw [expect_neg_ret, coin_toReal]
    norm_num
  have h3 := hlag (always true)
  have h4 := hlag (always false)
  rw [expect_neg_ret] at h1
  rw [expect_ret, coin_toReal] at h2
  rw [expect_ret] at h2 h3 h4 ⊢
  rw [toy_expect] at h3 h4
  simp only [Fin.sum_univ_one, always_toReal] at h3 h4
  simp [ret, History.discountedReturn, toy, History.last] at h3 h4
  constructor <;> linarith

example : ∃ (π : Pol) (lam : Fin 1 → ℝ),
    -1 / 2 ≤ ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h ∧
    ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h = 1 / 2 ∧ lam 0 = 1 := by
  obtain ⟨π, lam, hπ, -, hopt, hlag, -⟩ := constrained_utility_duality toy toy_stochastic () 1
    ret (fun (_ : Fin 1) h => -ret h) (fun _ => -1 / 2) ⟨coin, fun _ => by
      rw [expect_neg_ret, coin_toReal]
      norm_num⟩
  exact ⟨π, lam, hπ 0, forced π lam hπ hopt hlag⟩

-- Whatever `exists_optimal_mixture` returns for this problem, the mixture has exactly two
-- deterministic policies: no single deterministic policy is optimal.
private theorem mixture_card (k : ℕ) (d : Fin k → Pol) (α : Fin k → ℝ)
    (hdet : ∀ j t h, ∃ a, (d j).actionLaw t h = PMF.pure a) (hα1 : ∑ j, α j = 1) (π : Pol)
    (hπ : ∀ (t : ℕ) (h : History Unit Bool t), (law toy toy_stochastic π () t h).toReal =
      ∑ j, α j * (law toy toy_stochastic (d j) () t h).toReal)
    (hπG : ∀ _ : Fin 1, -1 / 2 ≤ ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h)
    (hopt : ∀ π' : Pol, (∀ _ : Fin 1,
        -1 / 2 ≤ ∑ h, (law toy toy_stochastic π' () 1 h).toReal * -ret h) →
      ∑ h, (law toy toy_stochastic π' () 1 h).toReal * ret h ≤
        ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h) :
    2 ≤ k := by
  by_contra hk
  have h2 := hopt coin fun _ => by
    rw [expect_neg_ret, coin_toReal]
    norm_num
  have h1 := hπG 0
  rw [expect_ret, coin_toReal] at h2
  rw [expect_neg_ret] at h1
  rw [expect_ret] at h2
  interval_cases k
  · simp at hα1
  · simp only [Fin.sum_univ_one] at hα1
    have hlaw : ∀ h, (law toy toy_stochastic π () 1 h).toReal =
        (law toy toy_stochastic (d 0) () 1 h).toReal := fun h => by
      rw [hπ, Fin.sum_univ_one, hα1, one_mul]
    have hE : (π.actionLaw 0 () true).toReal = ((d 0).actionLaw 0 () true).toReal := by
      rw [← expect_ret, ← expect_ret]
      exact sum_congr rfl fun h _ => by rw [hlaw]
    obtain ⟨a, ha⟩ := hdet 0 0 ()
    rw [hE, ha, PMF.pure_apply] at h1 h2
    cases a <;> simp at h1 h2 <;> linarith

example : ∃ k : ℕ, k = 2 ∧ ∃ (d : Fin k → Pol) (α : Fin k → ℝ),
    (∀ j t h, ∃ a, (d j).actionLaw t h = PMF.pure a) ∧ (∀ j, 0 < α j) ∧ ∑ j, α j = 1 ∧
    ∃ π : Pol, (∀ (t : ℕ) (h : History Unit Bool t), (law toy toy_stochastic π () t h).toReal =
        ∑ j, α j * (law toy toy_stochastic (d j) () t h).toReal) ∧
      -1 / 2 ≤ ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h ∧
      ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h = 1 / 2 := by
  obtain ⟨lam, -, k, hk, d, α, hdet, hα0, hα1, -, π, hπ, hπG, hopt⟩ :=
    exists_optimal_mixture toy toy_stochastic () 1 ret (fun (_ : Fin 1) h => -ret h)
      (fun _ => -1 / 2) ⟨coin, fun _ => by
        rw [expect_neg_ret, coin_toReal]
        norm_num⟩
  have h2 := mixture_card k d α hdet hα1 π hπ hπG hopt
  have h3 := hopt coin fun _ => by
    rw [expect_neg_ret, coin_toReal]
    norm_num
  have h4 := hπG 0
  rw [expect_ret, coin_toReal] at h3
  rw [expect_neg_ret] at h4
  refine ⟨k, by omega, d, α, hdet, hα0, hα1, π, hπ, hπG 0, ?_⟩
  rw [expect_ret] at h3 ⊢
  linarith

-- The constraint `0 ≤ E(-R²)` holds only for the policies that never play `true`, so no policy is
-- strictly feasible. Multipliers still exist: any multiplier given by `constrained_utility_duality`
-- is at least `1`, and the optimal value is `0`.
example : (∀ π : Pol, ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h ^ 2 ≤ 0) ∧
    ∃ (π : Pol) (lam : Fin 1 → ℝ),
      0 ≤ ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h ^ 2 ∧
      ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h = 0 ∧ 1 ≤ lam 0 ∧
      ∀ π' : Pol, ∑ h, (law toy toy_stochastic π' () 1 h).toReal *
          (ret h + ∑ i, lam i * -ret h ^ 2) - ∑ i, lam i * 0 ≤
        ∑ h, (law toy toy_stochastic π () 1 h).toReal * ret h := by
  have hsq : ∀ π : Pol, ∑ h, (law toy toy_stochastic π () 1 h).toReal * -ret h ^ 2 =
      -(π.actionLaw 0 () true).toReal := fun π => by
    rw [toy_expect]
    simp [ret, History.discountedReturn, toy, History.last]
  refine ⟨fun π => by rw [hsq]; exact neg_nonpos.2 ENNReal.toReal_nonneg, ?_⟩
  obtain ⟨π, lam, hπ, -, -, hlag, -⟩ := constrained_utility_duality toy toy_stochastic () 1 ret
    (fun (_ : Fin 1) h => -ret h ^ 2) (fun _ => 0) ⟨always false, fun _ => by
      rw [hsq, always_toReal]
      simp⟩
  have h1 := hπ 0
  have h3 := hlag (always true)
  rw [hsq] at h1
  rw [expect_ret, toy_expect] at h3
  simp only [Fin.sum_univ_one, always_toReal] at h3
  simp [ret, History.discountedReturn, toy, History.last] at h3
  have hp : (π.actionLaw 0 () true).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  refine ⟨π, lam, hπ 0, by rw [expect_ret, hp], by linarith, hlag⟩

end Cslib.Algorithms.Lean.MarkovDecision.ConstrainedUtility
