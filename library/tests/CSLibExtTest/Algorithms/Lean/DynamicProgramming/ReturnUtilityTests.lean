/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ReturnUtility
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for dynamic programming on budgets

* With `f(x) = x`, the first theorem gives the finite-horizon bound of value iteration for
  history-dependent policies.
* For `τ = 1` the conditional value at risk is the expected value.
* An exact process with five states, horizon `4` and `γ = 1`, where the best policy must look at
  the reward already earned: the best expected utility of `min(G - 4, 0)` is `-5/4`, while every
  policy of the time and the state gets `-3/2`; the best conditional value at risk at level `1/2`
  is `3/2`, while every policy of the time and the state gets at most `1`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.DynamicProgramming.ReturnUtility

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]

/-- The return `∑_{i < t} γ^i r(s_i, a_i)` of a history of length `t`. -/
noncomputable def ret (M : MDP S A ℝ) (γ : ℝ) : (t : ℕ) → History S A t → ℝ
  | 0, _ => 0
  | t + 1, h => ret M γ t h.1 + γ ^ t * M.reward (History.last t h.1) h.2.1

/-- The recursion on budgets for the utility `f` and the horizon `N`. -/
noncomputable def budgetValue [Nonempty A] (M : MDP S A ℝ) (γ : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    ℕ → S → ℝ → ℝ
  | 0, _, x => f x
  | n + 1, s, x => univ.sup' univ_nonempty fun a =>
      ∑ y, M.prob s a y * budgetValue M γ N f n y (x + γ ^ (N - n - 1) * M.reward s a)

/-! ### The expected return: value iteration -/

-- The expected return of a history-dependent policy is the sum of its discounted expected
-- rewards.
theorem sum_law_mul_ret (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) {available : S → Set A}
    (π : HistoryPolicy available) (s₀ : S) (N : ℕ) :
    ∑ h, (HistoryPolicy.law M hM π s₀ N h).toReal * ret M γ N h =
      ∑ t ∈ range N, γ ^ t * HistoryPolicy.expectedReward M hM π s₀ t := by
  induction N with
  | zero => simp [ret]
  | succ N ih =>
    rw [sum_range_succ, ← ih]
    have h1 : ∑ h : History S A (N + 1), (HistoryPolicy.law M hM π s₀ (N + 1) h).toReal *
        ret M γ (N + 1) h =
        ∑ p : History S A N × (A × S), (HistoryPolicy.law M hM π s₀ (N + 1) p).toReal *
          ret M γ N p.1 +
        γ ^ N * ∑ p : History S A N × (A × S), (HistoryPolicy.law M hM π s₀ (N + 1) p).toReal *
          M.reward (History.last N p.1) p.2.1 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by simp only [ret]; ring
    rw [h1, HistoryPolicy.sum_law_succ_mul M hM π s₀ N fun h _ _ => ret M γ N h]
    congr 1
    refine sum_congr rfl fun h _ => ?_
    have hmass : ∑ a, (π.actionLaw N h a).toReal = 1 :=
      (isRowStochastic_ofPMF fun _ : S => π.actionLaw N h).2 s₀
    simp only [← sum_mul, hM.2, one_mul, hmass]

/-- **The finite-horizon bound of value iteration as a special case.** With `f(x) = x` and
`c = 0`, the first theorem bounds the expected return of a history-dependent policy by `N` steps
of value iteration from `0`. -/
example [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ)
    {available : S → Set A} (π : HistoryPolicy available) (s₀ : S) :
    ∑ t ∈ range N, γ ^ t * HistoryPolicy.expectedReward M hM π s₀ t ≤
      valueIteration M γ N 0 s₀ := by
  have hJ : ∀ n ≤ N, ∀ s x, budgetValue M γ N id n s x =
      x + γ ^ (N - n) * valueIteration M γ n 0 s := by
    intro n hn
    induction n with
    | zero => intro s x; simp [budgetValue, valueIteration]
    | succ n ih =>
      intro s x
      have hk : 0 ≤ γ ^ (N - n - 1) := pow_nonneg hγ _
      have hq : ∀ a, ∑ y, M.prob s a y * budgetValue M γ N id n y
          (x + γ ^ (N - n - 1) * M.reward s a) =
          x + γ ^ (N - n - 1) * qValue M γ (valueIteration M γ n 0) s a := fun a => by
        have hpow : γ ^ (N - n) = γ ^ (N - n - 1) * γ := by
          rw [← pow_succ]
          congr 1
          omega
        simp only [ih (by omega), hpow]
        have e1 : ∀ y, M.prob s a y * (x + γ ^ (N - n - 1) * M.reward s a +
            γ ^ (N - n - 1) * γ * valueIteration M γ n 0 y) =
            M.prob s a y * (x + γ ^ (N - n - 1) * M.reward s a) +
              γ ^ (N - n - 1) * γ * (M.prob s a y * valueIteration M γ n 0 y) := fun y => by
          ring
        rw [sum_congr rfl fun y _ => e1 y, sum_add_distrib, ← sum_mul, hM.2, one_mul, ← mul_sum,
          qValue]
        ring
      have hv : valueIteration M γ (n + 1) 0 = bellman M γ (valueIteration M γ n 0) :=
        Function.iterate_succ_apply' _ _ _
      simp only [budgetValue, hq]
      rw [show N - (n + 1) = N - n - 1 by omega, hv, bellman]
      refine le_antisymm (sup'_le _ _ fun a _ => ?_) ?_
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ a)) hk)
      · obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ
          (qValue M γ (valueIteration M γ n 0) s) univ_nonempty
        rw [show univ.sup' univ_nonempty (qValue M γ (valueIteration M γ n 0) s) =
          qValue M γ (valueIteration M γ n 0) s a from
          le_antisymm (sup'_le _ _ fun b _ => ha b (mem_univ b)) (le_sup' _ (mem_univ a))]
        exact le_sup' (fun a => x + γ ^ (N - n - 1) *
          qValue M γ (valueIteration M γ n 0) s a) (mem_univ a)
  have h := (expected_utility_budget_recursion M hM γ N id (ret M γ) (fun _ => rfl)
    (fun _ _ _ _ => rfl) (budgetValue M γ N id) (fun _ _ => rfl) (fun _ _ _ => rfl) s₀ 0).2.1 π
  simp only [id, zero_add] at h
  rw [← sum_law_mul_ret M hM γ π s₀ N]
  refine h.trans (le_of_eq ?_)
  rw [hJ N le_rfl, Nat.sub_self, pow_zero, one_mul, zero_add]

/-! ### The conditional value at risk of one variable -/

/-- **Level one.** For `τ = 1` the largest value of `b + E min(X - b, 0)` is the expected value,
attained at the largest value of `X`. -/
example {Ω : Type} [Fintype Ω] (p X : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (b : ℝ)
    (hb : ∀ ω, X ω ≤ b) :
    (∀ x, x + ∑ ω, p ω * min (X ω - x) 0 ≤ ∑ ω, p ω * X ω) ∧
      b + ∑ ω, p ω * min (X ω - b) 0 = ∑ ω, p ω * X ω := by
  constructor
  · intro x
    have : ∑ ω, p ω * min (X ω - x) 0 ≤ ∑ ω, p ω * (X ω - x) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hp ω)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul] at this
    linarith
  · rw [sum_congr rfl fun ω _ => by rw [min_eq_left (by linarith [hb ω] : X ω - b ≤ 0)]]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    ring

/-! ### An exact process where the best policy looks at the reward already earned -/

/-- The rewards of the example: states `0, …, 4`, action `0` is safe and action `1` is risky in
state `3`; the two actions do the same elsewhere. -/
def R : Fin 5 → Fin 2 → ℝ := ![![0, 0], ![0, 0], ![4, 4], ![1, 0], ![-1, -1]]

/-- The transition probabilities of the example: `0` moves to `1` or `2`, which move to `3`; in
`3` the safe action moves to `0` and the risky action to `2` or `4`; `4` moves to `0`. -/
noncomputable def P : Fin 5 → Fin 2 → Fin 5 → ℝ :=
  ![![![0, 1 / 2, 1 / 2, 0, 0], ![0, 1 / 2, 1 / 2, 0, 0]],
    ![![0, 0, 0, 1, 0], ![0, 0, 0, 1, 0]],
    ![![0, 0, 0, 1, 0], ![0, 0, 0, 1, 0]],
    ![![1, 0, 0, 0, 0], ![0, 0, 1 / 2, 0, 1 / 2]],
    ![![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0]]]

/-- The process of the example. -/
noncomputable def ex : MDP (Fin 5) (Fin 2) ℝ := ⟨R, P⟩

theorem ex_stochastic : ex.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · fin_cases s <;> fin_cases a <;> fin_cases y <;> norm_num [ex, P]
  · fin_cases s <;> fin_cases a <;> simp [ex, P, Fin.sum_univ_five] <;> norm_num

-- The maximum over two actions.
theorem sup'_fin_two (g : Fin 2 → ℝ) : univ.sup' univ_nonempty g = max (g 0) (g 1) :=
  le_antisymm (sup'_le _ _ fun i _ => by fin_cases i <;> simp)
    (max_le (le_sup' g (mem_univ 0)) (le_sup' g (mem_univ 1)))

/-- The budget recursion of the example for `f(x) = min(x, 0)`. -/
noncomputable abbrev J : ℕ → Fin 5 → ℝ → ℝ := budgetValue ex 1 4 fun x => min x 0

-- The four steps of the recursion that the example uses.
theorem J_four (x : ℝ) : J 4 0 x =
    max (min (x + 1) 0) (min (x + 4) 0 / 2 + min (x - 1) 0 / 2) / 2 +
      max (min (x + 5) 0) (min (x + 8) 0 / 2 + min (x + 3) 0 / 2) / 2 := by
  have h1 : ∀ s y, J 1 s y = max (min (y + R s 0) 0) (min (y + R s 1) 0) := fun s y => by
    simp only [J, budgetValue, sup'_fin_two, one_pow, one_mul]
    simp only [ex, ← sum_mul]
    rw [show ∑ z, P s 0 z = 1 from ex_stochastic.2 s 0, show ∑ z, P s 1 z = 1 from
      ex_stochastic.2 s 1, one_mul, one_mul]
  have h2 : ∀ y, J 2 3 y = max (min (y + 1) 0) (min (y + 4) 0 / 2 + min (y - 1) 0 / 2) :=
    fun y => by
      have : J 2 3 y = max (∑ z, P 3 0 z * J 1 z (y + R 3 0))
          (∑ z, P 3 1 z * J 1 z (y + R 3 1)) := by
        simp only [J, budgetValue, sup'_fin_two, one_pow, one_mul]
        rfl
      rw [this]
      simp only [Fin.sum_univ_five, P, R, h1]
      norm_num
      ring_nf
  have h3 : ∀ s y, s = 1 ∨ s = 2 → J 3 s y = J 2 3 (y + R s 0) := fun s y hs => by
    have : J 3 s y = max (∑ z, P s 0 z * J 2 z (y + R s 0)) (∑ z, P s 1 z * J 2 z (y + R s 1)) := by
      simp only [J, budgetValue, sup'_fin_two, one_pow, one_mul]
      rfl
    rw [this]
    rcases hs with rfl | rfl <;> simp [Fin.sum_univ_five, P, R]
  have h4 : J 4 0 x = J 3 1 x / 2 + J 3 2 x / 2 := by
    have : J 4 0 x = max (∑ z, P 0 0 z * J 3 z (x + R 0 0))
        (∑ z, P 0 1 z * J 3 z (x + R 0 1)) := by
      simp only [J, budgetValue, sup'_fin_two, one_pow, one_mul]
      rfl
    rw [this]
    simp [Fin.sum_univ_five, P, R]
    ring
  rw [h4, h3 1 x (Or.inl rfl), h3 2 x (Or.inr rfl), h2, h2]
  simp only [R]
  norm_num
  ring_nf

/-- **The best expected utility of `min(G - 4, 0)` is `-5/4`.** By the first theorem it is the
largest expected utility of a history-dependent policy. -/
example : IsGreatest (Set.range fun π : HistoryPolicy (fun _ : Fin 5 => (Set.univ : Set (Fin 2))) =>
    ∑ h, (HistoryPolicy.law ex ex_stochastic π 0 4 h).toReal * min (-4 + ret ex 1 4 h) 0)
    (-5 / 4) := by
  have h := (expected_utility_budget_recursion ex ex_stochastic 1 4 (fun x => min x 0) (ret ex 1)
    (fun _ => rfl) (fun _ _ _ _ => rfl) J (fun _ _ => rfl) (fun _ _ _ => rfl) 0 (-4)).2.2.2
  rw [J_four] at h
  norm_num at h
  convert h using 1
  norm_num

/-- The values of a policy that depends on the time and the state only, through `q`. -/
noncomputable def markovValue (q : ℕ → Fin 5 → PMF (Fin 2)) : ℕ → Fin 5 → ℝ → ℝ
  | 0, _, x => min x 0
  | n + 1, s, x => ∑ a, (q (4 - n - 1) s a).toReal *
      ∑ y, P s a y * markovValue q n y (x + 1 ^ (4 - n - 1) * R s a)

-- The four steps of the policy recursion that the example uses: only the choice in state `3`
-- at time `2` matters.
theorem markovValue_four (q : ℕ → Fin 5 → PMF (Fin 2)) (x : ℝ) : markovValue q 4 0 x =
    ((q 2 3 0).toReal * min (x + 1) 0 +
        (q 2 3 1).toReal * (min (x + 4) 0 / 2 + min (x - 1) 0 / 2)) / 2 +
      ((q 2 3 0).toReal * min (x + 5) 0 +
        (q 2 3 1).toReal * (min (x + 8) 0 / 2 + min (x + 3) 0 / 2)) / 2 := by
  have hmass : ∀ t s, (q t s 0).toReal + (q t s 1).toReal = 1 := fun t s => by
    have := (isRowStochastic_ofPMF fun _ : Unit => q t s).2 ()
    simpa [Fin.sum_univ_two, ofPMF] using this
  have k1 : ∀ s y, s ≠ 3 → markovValue q 1 s y = min (y + R s 0) 0 := fun s y hs => by
    have : markovValue q 1 s y = ∑ a, (q 3 s a).toReal *
        ∑ z, P s a z * min (y + 1 ^ 3 * R s a) 0 := rfl
    rw [this]
    simp only [← sum_mul, show ∀ a, ∑ z, P s a z = 1 from ex_stochastic.2 s, one_mul, one_pow,
      Fin.sum_univ_two]
    have hR : R s 1 = R s 0 := by fin_cases s <;> simp_all [R]
    rw [hR, ← add_mul, hmass, one_mul]
  have k2 : ∀ y, markovValue q 2 3 y = (q 2 3 0).toReal * markovValue q 1 0 (y + 1) +
      (q 2 3 1).toReal * (markovValue q 1 2 y / 2 + markovValue q 1 4 y / 2) := fun y => by
    have : markovValue q 2 3 y = ∑ a, (q 2 3 a).toReal *
        ∑ z, P 3 a z * markovValue q 1 z (y + 1 ^ 2 * R 3 a) := rfl
    have e0 : ∑ z, P 3 0 z * markovValue q 1 z (y + 1 ^ 2 * R 3 0) =
        markovValue q 1 0 (y + 1) := by simp [Fin.sum_univ_five, P, R]
    have e1 : ∑ z, P 3 1 z * markovValue q 1 z (y + 1 ^ 2 * R 3 1) =
        markovValue q 1 2 y / 2 + markovValue q 1 4 y / 2 := by
      simp [Fin.sum_univ_five, P, R]
      ring
    rw [this, Fin.sum_univ_two, e0, e1]
  have k3 : ∀ s y, s = 1 ∨ s = 2 → markovValue q 3 s y = markovValue q 2 3 (y + R s 0) :=
    fun s y hs => by
      have : markovValue q 3 s y = ∑ a, (q 1 s a).toReal *
          ∑ z, P s a z * markovValue q 2 z (y + 1 ^ 1 * R s a) := rfl
      rw [this]
      rcases hs with rfl | rfl <;>
        simp [Fin.sum_univ_two, Fin.sum_univ_five, P, R, ← add_mul, hmass]
  have k4 : markovValue q 4 0 x = markovValue q 3 1 x / 2 + markovValue q 3 2 x / 2 := by
    have : markovValue q 4 0 x = ∑ a, (q 0 0 a).toReal *
        ∑ z, P 0 a z * markovValue q 3 z (x + 1 ^ 0 * R 0 a) := rfl
    rw [this]
    simp only [Fin.sum_univ_two, Fin.sum_univ_five, P, R]
    norm_num
    rw [← add_mul, hmass, one_mul]
    ring
  rw [k4, k3 1 x (Or.inl rfl), k3 2 x (Or.inr rfl), k2, k2, k1 0 _ (by decide),
    k1 2 _ (by decide), k1 4 _ (by decide), k1 0 _ (by decide), k1 2 _ (by decide),
    k1 4 _ (by decide)]
  simp only [R]
  norm_num
  ring_nf

-- The expected utility of a policy of the time and the state, by the first theorem.
theorem sum_law_markov (q : ℕ → Fin 5 → PMF (Fin 2))
    (π : HistoryPolicy (fun _ : Fin 5 => (Set.univ : Set (Fin 2))))
    (hπ : ∀ t < 4, ∀ h, π.actionLaw t h = q t (History.last t h)) (c : ℝ) :
    ∑ h, (HistoryPolicy.law ex ex_stochastic π 0 4 h).toReal * min (c + ret ex 1 4 h) 0 =
      markovValue q 4 0 c :=
  (expected_utility_budget_recursion ex ex_stochastic 1 4 (fun x => min x 0) (ret ex 1)
    (fun _ => rfl) (fun _ _ _ _ => rfl) J (fun _ _ => rfl) (fun _ _ _ => rfl) 0 c).1
    (fun t s _ => q t s) (markovValue q) (fun _ _ => rfl) (fun _ _ _ => rfl) π hπ

/-- **Policies of the time and the state get `-3/2`.** Whatever they do in state `3` at time
`2`, their expected utility of `min(G - 4, 0)` is `-3/2`, less than `-5/4`: after state `1`
(reward `0`) the risky action is better, after state `2` (reward `4`) the safe one, and both
histories reach state `3` at time `2`. -/
example (q : ℕ → Fin 5 → PMF (Fin 2))
    (π : HistoryPolicy (fun _ : Fin 5 => (Set.univ : Set (Fin 2))))
    (hπ : ∀ t < 4, ∀ h, π.actionLaw t h = q t (History.last t h)) :
    ∑ h, (HistoryPolicy.law ex ex_stochastic π 0 4 h).toReal * min (-4 + ret ex 1 4 h) 0 =
      -3 / 2 := by
  have hmass : (q 2 3 0).toReal + (q 2 3 1).toReal = 1 := by
    have := (isRowStochastic_ofPMF fun _ : Unit => q 2 3).2 ()
    simpa [Fin.sum_univ_two, ofPMF] using this
  rw [sum_law_markov q π hπ, markovValue_four]
  norm_num
  linear_combination (-3 / 2 : ℝ) * hmass

-- The conditional value at risk at level `1/2` written with the budget recursion.
theorem cvar_eq (x : ℝ) : -x + J 4 0 x / (1 / 2) =
    -x + max (min (x + 1) 0) (min (x + 4) 0 / 2 + min (x - 1) 0 / 2) +
      max (min (x + 5) 0) (min (x + 8) 0 / 2 + min (x + 3) 0 / 2) := by
  rw [J_four]
  ring

/-- **The best conditional value at risk at level `1/2` is `3/2`.** By the second theorem no
history-dependent policy exceeds `3/2`; by the first theorem some policy attains it (a greedy one
for the budget `-4`); every policy of the time and the state has conditional value at risk at
most `1`. -/
example :
    (∀ {available : Fin 5 → Set (Fin 2)} (π : HistoryPolicy available) (b : ℝ),
      b + (∑ h, (HistoryPolicy.law ex ex_stochastic π 0 4 h).toReal *
        min (ret ex 1 4 h - b) 0) / (1 / 2) ≤ 3 / 2) ∧
    (∃ π : HistoryPolicy (fun _ : Fin 5 => (Set.univ : Set (Fin 2))),
      4 + (∑ h, (HistoryPolicy.law ex ex_stochastic π 0 4 h).toReal *
        min (ret ex 1 4 h - 4) 0) / (1 / 2) = 3 / 2) ∧
    ∀ (q : ℕ → Fin 5 → PMF (Fin 2))
      (π : HistoryPolicy (fun _ : Fin 5 => (Set.univ : Set (Fin 2)))),
      (∀ t < 4, ∀ h, π.actionLaw t h = q t (History.last t h)) → ∀ b : ℝ,
      b + (∑ h, (HistoryPolicy.law ex ex_stochastic π 0 4 h).toReal *
        min (ret ex 1 4 h - b) 0) / (1 / 2) ≤ 1 := by
  -- the budget recursion never exceeds `3/2`
  have hW : ∀ b : ℝ, b + J 4 0 (-b) / (1 / 2) ≤ 3 / 2 := by
    intro b
    have h := cvar_eq (-b)
    rw [neg_neg] at h
    rw [h]
    have := min_le_left (-b + 1) 0; have := min_le_right (-b + 1) 0
    have := min_le_left (-b + 4) 0; have := min_le_right (-b + 4) 0
    have := min_le_left (-b - 1) 0; have := min_le_right (-b - 1) 0
    have := min_le_left (-b + 5) 0; have := min_le_right (-b + 5) 0
    have := min_le_left (-b + 8) 0; have := min_le_right (-b + 8) 0
    have := min_le_left (-b + 3) 0; have := min_le_right (-b + 3) 0
    rcases max_cases (min (-b + 1) 0) (min (-b + 4) 0 / 2 + min (-b - 1) 0 / 2) with
      ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases max_cases (min (-b + 5) 0) (min (-b + 8) 0 / 2 + min (-b + 3) 0 / 2) with
      ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rw [h1, h2] <;> linarith
  obtain ⟨b, -, -, hbound, -⟩ := conditional_value_at_risk_budget_recursion ex ex_stochastic 1 4
    (ret ex 1) (fun _ => rfl) (fun _ _ _ _ => rfl) J (fun _ _ => rfl) (fun _ _ _ => rfl) 0
    (τ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨fun π x => (hbound π x).trans (hW b), ?_, fun q π hπ b => ?_⟩
  · obtain ⟨⟨π, hπ⟩, -⟩ := (expected_utility_budget_recursion ex ex_stochastic 1 4
      (fun x => min x 0) (ret ex 1) (fun _ => rfl) (fun _ _ _ _ => rfl) J (fun _ _ => rfl)
      (fun _ _ _ => rfl) 0 (-4)).2.2.2
    refine ⟨π, ?_⟩
    have hsub : ∀ h : History (Fin 5) (Fin 2) 4, min (ret ex 1 4 h - 4) 0 =
        (fun x => min x 0) (-4 + ret ex 1 4 h) := fun h => by simp only; ring_nf
    simp only [hsub]
    rw [show (∑ h, (HistoryPolicy.law ex ex_stochastic π 0 4 h).toReal *
      min (-4 + ret ex 1 4 h) 0) = J 4 0 (-4) from hπ, J_four]
    norm_num
  · have hmass : (q 2 3 0).toReal + (q 2 3 1).toReal = 1 := by
      have := (isRowStochastic_ofPMF fun _ : Unit => q 2 3).2 ()
      simpa [Fin.sum_univ_two, ofPMF] using this
    have hsub : ∀ h : History (Fin 5) (Fin 2) 4, min (ret ex 1 4 h - b) 0 =
        min (-b + ret ex 1 4 h) 0 := fun h => by ring_nf
    simp only [hsub]
    rw [sum_law_markov q π hπ, markovValue_four]
    set p₀ := (q 2 3 0).toReal
    set p₁ := (q 2 3 1).toReal
    have hp₀ : 0 ≤ p₀ := ENNReal.toReal_nonneg
    have hp₁ : 0 ≤ p₁ := ENNReal.toReal_nonneg
    -- the two deterministic choices give at most `1`
    have hA : b + min (-b + 1) 0 + min (-b + 5) 0 ≤ 1 := by
      have := min_le_left (-b + 1) 0; have := min_le_right (-b + 5) 0; linarith
    have hB : b + min (-b + 4) 0 / 2 + min (-b - 1) 0 / 2 + min (-b + 8) 0 / 2 +
        min (-b + 3) 0 / 2 ≤ 1 := by
      have := min_le_left (-b - 1) 0; have := min_le_left (-b + 3) 0
      have := min_le_right (-b + 4) 0; have := min_le_right (-b + 8) 0; linarith
    have key : b + ((p₀ * min (-b + 1) 0 + p₁ * (min (-b + 4) 0 / 2 + min (-b - 1) 0 / 2)) / 2 +
        (p₀ * min (-b + 5) 0 + p₁ * (min (-b + 8) 0 / 2 + min (-b + 3) 0 / 2)) / 2) / (1 / 2) =
        p₀ * (b + min (-b + 1) 0 + min (-b + 5) 0) + p₁ * (b + min (-b + 4) 0 / 2 +
          min (-b - 1) 0 / 2 + min (-b + 8) 0 / 2 + min (-b + 3) 0 / 2) := by
      linear_combination (-b) * hmass
    rw [key]
    linarith [mul_le_mul_of_nonneg_left hA hp₀, mul_le_mul_of_nonneg_left hB hp₁]

end CSLibExtTest.Algorithms.Lean.DynamicProgramming.ReturnUtility
