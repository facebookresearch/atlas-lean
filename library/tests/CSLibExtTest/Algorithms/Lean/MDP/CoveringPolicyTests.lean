/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CoveringPolicy

/-!
# Tests for the covering policy

* One state: every policy visits it with probability $1$, and every policy maximizes the product.
* Two states, the first action staying in the first state and the second moving to the absorbing
  second state, discount $3/4$, start in the first state: the policy that moves with probability
  $1/3$ visits both states with probability $1/2$, maximizes the product, $1/4$, and no policy
  visits a state with probability above $1 = 2 \cdot 1/2$.
* The process with a rare state for $m = 2$ and $k = 1$: the policy that takes the second action
  with probability $1/3$ has the greatest entropy of the visit law, since after the first step it
  gives $1/2$ to $c$ and $1/6$ to each other state, and $1/3 \le k/m^k = 1/2$.
* The process with a rare state for $m, k \ge 1$: the covering policy visits $b$ at least
  $1/(m + 3)$ times as much as the policy that always takes the second action, that is at least
  $\gamma/(2k(m + 3))$; the policy that takes each action with probability $1/2$ visits every state.

Every hypothesis is proved.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.CoveringPolicy
  Cslib.Algorithms.Lean.MarkovDecision.DiscountedLP Finset
open Real (negMulLog)

namespace CoveringPolicyTests

/-! ### One state -/

private def oneState : MDP Unit (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

private theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

-- With one state every policy visits it with probability `1` and maximizes the product.
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : Unit → Fin 2 → ℝ) (hπ : IsRowStochastic π) :
    stateVisits oneState γ oneState_stochastic hγ0 hγ1 (fun _ => 1) π hπ () = 1 ∧
    ∀ (π' : Unit → Fin 2 → ℝ) (hπ' : IsRowStochastic π'),
      ∏ s, stateVisits oneState γ oneState_stochastic hγ0 hγ1 (fun _ => 1) π' hπ' s ≤
        ∏ s, stateVisits oneState γ oneState_stochastic hγ0 hγ1 (fun _ => 1) π hπ s := by
  have hone : ∀ (π : Unit → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      stateVisits oneState γ oneState_stochastic hγ0 hγ1 (fun _ => 1) π hπ () = 1 := by
    intro π hπ
    have h := sum_occupancy oneState_stochastic hγ0 hγ1 hπ (μ := fun _ => (1 : ℝ)) (by simp)
    rw [Fintype.sum_prod_type, Fintype.sum_unique] at h
    exact h
  obtain ⟨-, h2, -⟩ := covering_policy oneState_stochastic hγ0 hγ1 (μ := fun _ => 1)
    (fun _ => zero_le_one)
  refine ⟨hone π hπ, (h2 π hπ fun s => by rw [hone]; exact one_pos).2 fun π' hπ' => ?_⟩
  simp [hone]

/-! ### Two states -/

-- From the first state the first action stays and the second moves to the second state, which
-- is absorbing.
private def twoStates : MDP (Fin 2) (Fin 2) ℝ where
  reward _ _ := 0
  prob s a s' := if s = 0 ∧ a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)

private theorem twoStates_stochastic : twoStates.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [twoStates]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> simp [twoStates]

-- The policy that moves with probability `1 / 3`.
private noncomputable def third : Fin 2 → Fin 2 → ℝ := fun _ a => ![2 / 3, 1 / 3] a

private theorem third_stochastic : IsRowStochastic third := by
  refine ⟨fun s a => ?_, fun s => ?_⟩
  · fin_cases a <;> norm_num [third]
  · simp [third, Fin.sum_univ_two]
    norm_num

-- With the discount `3 / 4` from the first state, the policy `third` visits both states with
-- probability `1 / 2`.
private theorem third_visits (s : Fin 2) :
    stateVisits twoStates (3 / 4) twoStates_stochastic (by norm_num) (by norm_num) ![1, 0] third
      third_stochastic s = 1 / 2 := by
  have hd : DualFeasible twoStates (3 / 4) ![1, 0] (fun p => 2 * third p.1 p.2) := by
    refine ⟨fun p => mul_nonneg zero_le_two (third_stochastic.1 _ _), fun t => ?_⟩
    fin_cases t <;> simp [twoStates, third, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  have h := occupancy_div_eq_of_factor twoStates_stochastic (by norm_num) (by norm_num)
    third_stochastic hd (fun _ => 2) (fun _ _ => rfl)
  have ha : ∀ a, occupancy twoStates (3 / 4) twoStates_stochastic (by norm_num) (by norm_num)
      third third_stochastic ![1, 0] (s, a) = 1 / 4 * (2 * third s a) := by
    intro a
    rw [← h (s, a)]
    ring
  rw [stateVisits, sum_congr rfl fun a _ => ha a, ← mul_sum, ← mul_sum, third_stochastic.2]
  norm_num

-- The policy `third` maximizes the product of the visit probabilities, `1 / 4`, and no policy
-- visits a state with probability above `2 · 1 / 2`.
example : (∀ (π : Fin 2 → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      ∏ s, stateVisits twoStates (3 / 4) twoStates_stochastic (by norm_num) (by norm_num) ![1, 0]
        π hπ s ≤ 1 / 4) ∧
    ∀ (π : Fin 2 → Fin 2 → ℝ) (hπ : IsRowStochastic π) (s : Fin 2),
      stateVisits twoStates (3 / 4) twoStates_stochastic (by norm_num) (by norm_num) ![1, 0]
        π hπ s ≤ 1 := by
  have hμ : ∀ s, 0 ≤ (![1, 0] : Fin 2 → ℝ) s := fun s => by fin_cases s <;> simp
  obtain ⟨-, h2, h3⟩ := covering_policy (γ := 3 / 4) twoStates_stochastic (by norm_num)
    (by norm_num) hμ
  have hpos : ∀ s, 0 < stateVisits twoStates (3 / 4) twoStates_stochastic (by norm_num)
      (by norm_num) ![1, 0] third third_stochastic s := fun s => by rw [third_visits]; norm_num
  have hmax := (h2 third third_stochastic hpos).2 fun π hπ => by
    have h1 := sum_occupancy (γ := 3 / 4) twoStates_stochastic (by norm_num) (by norm_num) hπ
      (μ := ![1, 0]) (by simp [Fin.sum_univ_two])
    rw [Fintype.sum_prod_type] at h1
    simp only [third_visits, Fintype.card_fin]
    have : ∑ s, stateVisits twoStates (3 / 4) twoStates_stochastic (by norm_num) (by norm_num)
        ![1, 0] π hπ s = 1 := h1
    rw [Fin.sum_univ_two] at this ⊢
    norm_num
    linarith
  refine ⟨fun π hπ => ?_, fun π hπ s => ?_⟩
  · have := hmax π hπ
    simp only [third_visits, prod_const, card_univ, Fintype.card_fin] at this
    linarith
  · have := h3 third third_stochastic hpos hmax π hπ s
    rw [third_visits, Fintype.card_fin] at this
    linarith

/-! ### The process with a rare state, `m = 2` and `k = 1` -/

-- The policy that takes the second action with probability `1 / 3`.
private noncomputable def thirdRare : Fin 3 ⊕ Fin 2 → Fin 2 → ℝ := fun _ a => ![2 / 3, 1 / 3] a

private theorem thirdRare_stochastic : IsRowStochastic thirdRare := by
  refine ⟨fun s a => ?_, fun s => ?_⟩
  · fin_cases a <;> norm_num [thirdRare]
  · simp [thirdRare, Fin.sum_univ_two]
    norm_num

-- The policy `thirdRare` has the greatest entropy of the visit law: after the first step it gives
-- `1 / 2` to `c` and `1 / 6` to each other state. The bound `1 / 3 ≤ k / m ^ k = 1 / 2` holds.
example {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ (π : Fin 3 ⊕ Fin 2 → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      ∑ s, negMulLog (stateVisits (rareStateMDP 2 1) γ (rareStateMDP_stochastic (by norm_num))
        hγ0.le hγ1 (fun s => if s = Sum.inl 0 then 1 else 0) π hπ s) ≤
      ∑ s, negMulLog (stateVisits (rareStateMDP 2 1) γ (rareStateMDP_stochastic (by norm_num))
        hγ0.le hγ1 (fun s => if s = Sum.inl 0 then 1 else 0) thirdRare thirdRare_stochastic s)) ∧
    thirdRare (Sum.inl 0) 1 ≤ 1 / 2 := by
  obtain ⟨hval, hmaxE⟩ := maxEntropy_misses_rare_state (m := 2) (k := 1) (by norm_num) hγ0 hγ1
  have hE : ∀ (π : Fin 3 ⊕ Fin 2 → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      ∑ s, negMulLog (stateVisits (rareStateMDP 2 1) γ (rareStateMDP_stochastic (by norm_num))
        hγ0.le hγ1 (fun s => if s = Sum.inl 0 then 1 else 0) π hπ s) =
      negMulLog (1 - γ) + negMulLog (γ / 2) + negMulLog (γ * π (Sum.inl 0) 1 / 2) +
        2 * negMulLog (γ * (1 - π (Sum.inl 0) 1) / 4) := by
    intro π hπ
    obtain ⟨h0, h1, h2, h3⟩ := hval π hπ
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, h2, h3, h3]
    push_cast
    ring_nf
  have hmax : ∀ (π : Fin 3 ⊕ Fin 2 → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      ∑ s, negMulLog (stateVisits (rareStateMDP 2 1) γ (rareStateMDP_stochastic (by norm_num))
        hγ0.le hγ1 (fun s => if s = Sum.inl 0 then 1 else 0) π hπ s) ≤
      ∑ s, negMulLog (stateVisits (rareStateMDP 2 1) γ (rareStateMDP_stochastic (by norm_num))
        hγ0.le hγ1 (fun s => if s = Sum.inl 0 then 1 else 0) thirdRare thirdRare_stochastic s) := by
    intro π hπ
    rw [hE, hE]
    set w := π (Sum.inl 0) 1
    have hw0 : 0 ≤ w := hπ.1 _ _
    have hw1 : w ≤ 1 := by
      have := hπ.2 (Sum.inl 0)
      rw [Fin.sum_univ_two] at this
      linarith [hπ.1 (Sum.inl 0) 0]
    have hJ : (1 / 3 : ℝ) • negMulLog (γ * w / 2) + (2 / 3 : ℝ) • negMulLog (γ * (1 - w) / 4) ≤
        negMulLog ((1 / 3 : ℝ) • (γ * w / 2) + (2 / 3 : ℝ) • (γ * (1 - w) / 4)) :=
      Real.concaveOn_negMulLog.2 (by simp only [Set.mem_Ici]; positivity)
        (by
          simp only [Set.mem_Ici]
          exact div_nonneg (mul_nonneg hγ0.le (by linarith)) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hJ
    have hmean : 1 / 3 * (γ * w / 2) + 2 / 3 * (γ * (1 - w) / 4) = γ / 6 := by ring
    rw [hmean] at hJ
    have h13 : thirdRare (Sum.inl 0) 1 = 1 / 3 := by simp [thirdRare]
    rw [h13, show γ * (1 / 3) / 2 = γ / 6 by ring, show γ * (1 - 1 / 3) / 4 = γ / 6 by ring]
    linarith
  refine ⟨hmax, ?_⟩
  have := (hmaxE thirdRare thirdRare_stochastic hmax).1
  norm_num at this ⊢
  linarith

/-! ### The covering policy of the process with a rare state -/

-- The covering policy visits `b` at least `1 / (m + 3)` times as often as the policy that always
-- takes the second action.
example {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (π : Fin 3 ⊕ Fin m → Fin 2 → ℝ) (hπ : IsRowStochastic π),
      (∀ (π' : Fin 3 ⊕ Fin m → Fin 2 → ℝ) (hπ' : IsRowStochastic π'),
        ∏ s, stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π' hπ' s ≤
        ∏ s, stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm) hγ0.le hγ1
          (fun s => if s = Sum.inl 0 then 1 else 0) π hπ s) ∧
      γ / (2 * k) ≤ (m + 3) * stateVisits (rareStateMDP m k) γ (rareStateMDP_stochastic hm)
        hγ0.le hγ1 (fun s => if s = Sum.inl 0 then 1 else 0) π hπ (Sum.inl 2) := by
  have hμ : ∀ s : Fin 3 ⊕ Fin m, 0 ≤ (if s = Sum.inl 0 then (1 : ℝ) else 0) := fun s => by
    split_ifs <;> norm_num
  obtain ⟨h1, -, h3⟩ := covering_policy (rareStateMDP_stochastic (k := k) hm) hγ0.le hγ1 hμ
  obtain ⟨π, hπ, hmax, hcov⟩ := h1 ⟨0⟩
  obtain ⟨hval, -⟩ := maxEntropy_misses_rare_state (k := k) hm hγ0 hγ1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : (1 : ℝ) / (2 * k) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- the policy that takes each action with probability `1 / 2` visits every state
  have hhalf : IsRowStochastic (fun (_ : Fin 3 ⊕ Fin m) (_ : Fin 2) => (1 / 2 : ℝ)) :=
    ⟨fun _ _ => by norm_num, fun _ => by norm_num [Fin.sum_univ_two]⟩
  have hpos := hcov ⟨_, hhalf, fun s => by
    obtain ⟨h0, h1, h2, h3⟩ := hval _ hhalf
    rcases s with s | i
    · fin_cases s
      · simp only [Fin.zero_eta] at h0 ⊢; rw [h0]; linarith
      · simp only [Fin.mk_one] at h1 ⊢; rw [h1]; exact mul_pos hγ0 (by linarith)
      · rw [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, h2]; positivity
    · rw [h3 i]; positivity⟩
  refine ⟨π, hπ, hmax, ?_⟩
  have hb := h3 π hπ hpos hmax (detPolicy fun _ => 1) (isRowStochastic_detPolicy _) (Sum.inl 2)
  rw [(hval _ _).2.2.1] at hb
  simp only [detPolicy, ↓reduceIte, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hb
  norm_num at hb
  linarith

end CoveringPolicyTests
