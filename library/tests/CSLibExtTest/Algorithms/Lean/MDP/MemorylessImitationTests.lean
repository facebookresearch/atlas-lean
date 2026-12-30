/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MemorylessImitation
import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import Mathlib.Tactic.NormNum

/-!
# Tests for memoryless imitation

* One step: the mean of any function of the state and the action at the first step is kept.
* A deterministic policy that alternates its actions: its imitation has the same expected rewards,
  the first one equal to `1`.
* A state never reached: the imitation plays the fallback law there.
* The policy that repeats a fair first coin: the laws of the return, `(1/2, 0, 1/2)` against
  `(1/4, 1/2, 1/4)`.
* Two teachers that always play one action each, mixed with weights `1/2`.
-/

open Finset
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy
open Cslib.Algorithms.Lean.MarkovDecision.MemorylessImitation

namespace CSLibExtTest.Algorithms.Lean.MDP.MemorylessImitation

-- One state and two actions; the action `true` pays `1`.
private noncomputable def coin : MDP Unit Bool ℝ := ⟨fun _ a ↦ if a then 1 else 0, fun _ _ _ ↦ 1⟩

private theorem coin_stochastic : coin.Stochastic :=
  ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [coin]⟩

/-! ### One step -/

-- Over one step the imitation has the same mean of every function of the state and the action.
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] (M : MDP S A ℝ)
    (hM : M.Stochastic) (s₀ : S) {available : S → Set A} (π : HistoryPolicy available)
    (ν : ℕ → S → PMF A) (g : ℕ → S → A → ℝ) :
    ∑ p : History S A 0 × (A × S), (law M hM (imitation (pairLaw M hM π s₀) ν) s₀ 1 p).toReal *
        g 0 (History.last 0 p.1) p.2.1 =
      ∑ p : History S A 0 × (A × S), (law M hM π s₀ 1 p).toReal *
        g 0 (History.last 0 p.1) p.2.1 := by
  have h := (imitation_same_values M hM s₀ π ν).2.2 g 1
  simpa using h

/-! ### A deterministic policy that alternates -/

-- The policy that plays `true` first and then the opposite of its previous action.
private noncomputable def alternate : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) where
  actionLaw t h := match t, h with
    | 0, _ => PMF.pure true
    | _ + 1, h => PMF.pure (!h.2.1)
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- Its imitation has the same expected rewards; the first one is `1`.
example (ν : ℕ → Unit → PMF Bool) :
    (∀ t, expectedReward coin coin_stochastic (imitation (pairLaw coin coin_stochastic alternate ())
      ν) () t = expectedReward coin coin_stochastic alternate () t) ∧
    expectedReward coin coin_stochastic alternate () 0 = 1 := by
  refine ⟨(imitation_same_values coin coin_stochastic () alternate ν).1, ?_⟩
  have hl0 : (law coin coin_stochastic alternate () 0 ()).toReal = 1 := by
    rw [law_toReal_apply]
    simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin]
  simp only [expectedReward, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
  rw [law_toReal_apply_succ, law_toReal_apply_succ]
  simp only [hl0]
  simp [alternate, coin]

/-! ### A state never reached -/

-- Two states, and every action keeps the state: from the start state `true` the state `false`
-- is never reached, and there the imitation plays the fallback law.
example (π : HistoryPolicy (fun _ : Bool ↦ (Set.univ : Set Bool))) (ν : ℕ → Bool → PMF Bool) :
    let M : MDP Bool Bool ℝ := ⟨fun _ a ↦ if a then 1 else 0, fun s _ s' ↦ if s = s' then 1 else 0⟩
    ∀ hM : M.Stochastic, (imitation (pairLaw M hM π true) ν).actionLaw 0 false = ν 0 false := by
  intro M hM
  have hflow := (pairLaw_imitation M hM true).1 π
  have h0 : ∑ b, pairLaw M hM π true 0 false b = 0 := by rw [hflow.2.1]; simp
  have hz : ∑ b, max (pairLaw M hM π true 0 false b) 0 = 0 := by
    simp only [max_eq_left (hflow.1 0 false _)]
    exact h0
  simp only [imitation, History.last]
  rw [dite_eq_left_of_eq_true (eq_true hz)]

/-! ### The policy that repeats a fair first coin -/

-- A fair coin.
private noncomputable def fair : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

-- The policy that plays a fair coin first and then repeats its previous action.
private noncomputable def repeatCoin : HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) where
  actionLaw t h := match t, h with
    | 0, _ => fair
    | _ + 1, h => PMF.pure h.2.1
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- The return is `0` or `2` with probability `1/2` each, against `0`, `1`, `2` with probabilities
-- `1/4`, `1/2`, `1/4` for the imitation; the best of two episodes has the means `3/2` and `11/8`.
example (ν : ℕ → Unit → PMF Bool) :
    let R : History Unit Bool 2 → ℝ := fun h ↦
      coin.reward h.1.1 h.1.2.1 + coin.reward h.1.2.2 h.2.1
    let π' := imitation (pairLaw coin coin_stochastic repeatCoin ()) ν
    (∑ h, (law coin coin_stochastic repeatCoin () 2 h).toReal * if R h = 1 then 1 else 0) = 0 ∧
      (∑ h, (law coin coin_stochastic π' () 2 h).toReal * if R h = 1 then 1 else 0) = 1 / 2 ∧
      (∑ h, ∑ h', (law coin coin_stochastic π' () 2 h).toReal *
        (law coin coin_stochastic π' () 2 h').toReal * max (R h) (R h')) = 11 / 8 := by
  intro R π'
  have h0 : ∀ s a, (repeatCoin.actionLaw 0 s a).toReal = 1 / 2 := fun s a ↦ by
    simp [repeatCoin, fair]
  have h1 : ∀ (h : History Unit Bool 1) a,
      (repeatCoin.actionLaw 1 h a).toReal = if a = h.2.1 then 1 else 0 := fun h a ↦ by
    simp only [repeatCoin, PMF.pure_apply]
    split_ifs <;> simp
  obtain ⟨-, hP1, -, -, hQ1, -, -, -, -, -, -, hB⟩ :=
    return_law_not_preserved coin coin_stochastic (fun _ _ ↦ rfl) repeatCoin h0 h1 ν
  exact ⟨hP1, hQ1, hB⟩

/-! ### Two teachers -/

-- The teachers always play `true` and always play `false`; mixed with weights `1/2`, the imitation
-- of the pooled data has the mean of their discounted values.
example (ν : ℕ → Unit → PMF Bool) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let π : Bool → HistoryPolicy (fun _ : Unit ↦ (Set.univ : Set Bool)) := fun b ↦
      ofStationary (fun _ ↦ b)
    let q : ℕ → Unit → Bool → ℝ := fun t s a ↦
      ∑ k, (1 / 2 : ℝ) * pairLaw coin coin_stochastic (π k) () t s a
    discountedValue coin coin_stochastic (imitation q ν) () γ =
      1 / 2 * discountedValue coin coin_stochastic (π true) () γ +
        1 / 2 * discountedValue coin coin_stochastic (π false) () γ := by
  intro π q
  have h := (imitation_of_mixture coin coin_stochastic () π (w := fun _ ↦ 1 / 2)
    (fun _ ↦ by norm_num) (by simp) ν).2.2.2 γ hγ0 hγ1
  rw [h, Fintype.sum_bool]

end CSLibExtTest.Algorithms.Lean.MDP.MemorylessImitation
