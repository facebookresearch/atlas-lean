/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.UnitOfRewards
import CSLibExt.MachineLearning.UCB1.Basic

/-!
# The unit of the rewards: tests

Two arms with exact rewards whose choice in round `3` changes between euros and cents; the
same unit and zero point; the greedy rule; the rule whose bonus is multiplied by the range seen,
on two stacks that differ by the unit `100` and the zero point `1`, and on equal rewards; the
horizon `n = K`; UCB1 as the rule with `β = 1`; and the two conditions of the UCB1 bonus for two
arms.
-/

namespace CSLibExtTest.MachineLearning.Bandit.UnitOfRewards

open Real Finset Cslib.MachineLearning.UnitOfRewards Cslib.MachineLearning.UCB1

-- For `t ≥ K` the least-index run plays the unique index maximizer if there is one.
@[nolint docBlame]
theorem indexArm_eq_of_forall_lt {K : ℕ} [NeZero K] (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) {t : ℕ}
    (ht : K ≤ t) {m : Fin K}
    (hm : ∀ k, k ≠ m → ι t (fun j ↦ Nat.count (indexArm ι · = j) t) k <
      ι t (fun j ↦ Nat.count (indexArm ι · = j) t) m) : indexArm ι t = m := by
  by_contra h
  have := (isIndexRun_indexArm ι).2 t ht m
  linarith [hm _ h]

-- For `t ≥ K` the least-index run plays the least arm of maximal index.
@[nolint docBlame]
theorem indexArm_eq_of_least {K : ℕ} [NeZero K] (ι : ℕ → (Fin K → ℕ) → Fin K → ℝ) {t : ℕ}
    (ht : K ≤ t) {m : Fin K}
    (hm : ∀ k, ι t (fun j ↦ Nat.count (indexArm ι · = j) t) k ≤
      ι t (fun j ↦ Nat.count (indexArm ι · = j) t) m)
    (hl : ∀ k, ι t (fun j ↦ Nat.count (indexArm ι · = j) t) m ≤
      ι t (fun j ↦ Nat.count (indexArm ι · = j) t) k → m ≤ k) : indexArm ι t = m := by
  rw [indexArm_eq_argmax, dite_eq_right (not_lt.mpr ht)]
  have : (List.finRange K).argmax (ι t fun j ↦ Nat.count (indexArm ι · = j) t) = some m := by
    rw [List.argmax_eq_some_iff]
    refine ⟨List.mem_finRange m, fun a _ ↦ hm a, fun a _ h ↦ ?_⟩
    rw [List.idxOf_finRange, List.idxOf_finRange]
    exact hl a h
  rw [this, Option.getD_some]

-- The stacks of the two-arm example: the first arm always pays `1`, the second `0`.
@[nolint docBlame]
noncomputable def euros : Fin 2 → ℕ → ℝ := fun j _ ↦ if j = 0 then 1 else 0

-- The bonus `1/s`.
@[nolint docBlame]
noncomputable def invBonus : ℕ → ℕ → ℝ := fun _ N ↦ 1 / N

-- The plays of rounds `0`, `1`, `2` of the least-index rule with bonus `3/s`, in any unit
-- `c ≥ 0`, are the arms `0`, `1`, `0`.
@[nolint docBlame]
theorem first_three (c : ℝ) (hc : 0 ≤ c) :
    indexArm (bonusIndex invBonus 3 (fun j m ↦ c * euros j m)) 0 = 0 ∧
    indexArm (bonusIndex invBonus 3 (fun j m ↦ c * euros j m)) 1 = 1 ∧
    indexArm (bonusIndex invBonus 3 (fun j m ↦ c * euros j m)) 2 = 0 := by
  set ι := bonusIndex invBonus 3 (fun j m ↦ c * euros j m)
  have h0 : indexArm ι 0 = 0 := indexArm_of_lt ι (by norm_num)
  have h1 : indexArm ι 1 = 1 := indexArm_of_lt ι (by norm_num)
  refine ⟨h0, h1, indexArm_eq_of_least ι le_rfl (fun k ↦ ?_) (fun k _ ↦ Fin.zero_le k)⟩
  have hc0 : ∀ j : Fin 2, Nat.count (indexArm ι · = j) 2 = 1 := fun j ↦ by
    fin_cases j <;> simp [Nat.count_succ, h0, h1]
  simp only [ι, bonusIndex, hc0]
  fin_cases k <;> simp [euros, invBonus, hc]

/-- **In euros the least-index rule with bonus `3/s` plays the second arm in round `3`, in cents
the first.** Rounds are counted from `0`. The first arm always pays `1` euro and the second `0`;
after the plays `0, 1, 0` the first arm has the index `1 + 3/2` and the second `0 + 3`, while in
cents they are `100 + 3/2` and `3`. -/
theorem cents_change_choice :
    indexArm (bonusIndex invBonus 3 (fun j m ↦ 1 * euros j m)) 3 = 1 ∧
    indexArm (bonusIndex invBonus 3 (fun j m ↦ 100 * euros j m)) 3 = 0 := by
  constructor
  · obtain ⟨h0, h1, h2⟩ := first_three 1 zero_le_one
    set ι := bonusIndex invBonus 3 (fun j m ↦ 1 * euros j m)
    have hc : ∀ j : Fin 2, Nat.count (indexArm ι · = j) 3 = if j = 0 then 2 else 1 := fun j ↦ by
      fin_cases j <;> simp [Nat.count_succ, h0, h1, h2]
    refine indexArm_eq_of_forall_lt ι (by norm_num) fun k hk ↦ ?_
    have hk0 : k = 0 := by fin_cases k <;> simp_all
    subst hk0
    simp only [ι, bonusIndex, hc]
    simp [euros, invBonus]
    norm_num
  · obtain ⟨h0, h1, h2⟩ := first_three 100 (by norm_num)
    set ι := bonusIndex invBonus 3 (fun j m ↦ 100 * euros j m)
    have hc : ∀ j : Fin 2, Nat.count (indexArm ι · = j) 3 = if j = 0 then 2 else 1 := fun j ↦ by
      fin_cases j <;> simp [Nat.count_succ, h0, h1, h2]
    refine indexArm_eq_of_forall_lt ι (by norm_num) fun k hk ↦ ?_
    have hk1 : k = 1 := by fin_cases k <;> simp_all
    subst hk1
    simp only [ι, bonusIndex, hc]
    simp [euros, invBonus]
    norm_num

/-- **On these stacks the least-index rule with bonus `3/s` in cents is the least-index rule with
bonus `3/(100 s)` in euros.** -/
theorem cents_are_a_smaller_constant :
    indexArm (bonusIndex invBonus 3 (fun j m ↦ 100 * euros j m + 0)) =
      indexArm (bonusIndex invBonus (3 / 100) euros) :=
  (unit_is_exploration_constant invBonus 3 euros (by norm_num) 0).2.2.1

/-- **The same unit and zero point leave the least-index run unchanged.** For `c = 1` and `d = 0`,
every bonus, every constant and all stacks. -/
theorem same_unit {K : ℕ} [NeZero K] (b : ℕ → ℕ → ℝ) (β : ℝ) (x : Fin K → ℕ → ℝ) :
    indexArm (bonusIndex b β (fun j m ↦ 1 * x j m + 0)) = indexArm (bonusIndex b β x) := by
  have := (unit_is_exploration_constant b β x one_pos 0).2.2.1
  rwa [div_one] at this

/-- **The greedy least-index rule is the same in cents with the zero point `1`.** For `β = 0`,
every bonus and all stacks. -/
theorem greedy_in_cents {K : ℕ} [NeZero K] (b : ℕ → ℕ → ℝ) (x : Fin K → ℕ → ℝ) :
    indexArm (bonusIndex b 0 (fun j m ↦ 100 * x j m + 1)) = indexArm (bonusIndex b 0 x) :=
  (unit_is_exploration_constant b 0 x (by norm_num) 1).2.2.2

/-- **In euros the range of the rewards seen after one play of each arm is `1`, in cents with
the zero point `1` it is `100`, and the rule that multiplies its bonus by the range makes the
same choices on both.** -/
theorem range_in_cents (b : ℕ → ℕ → ℝ) (β : ℝ) :
    rangeSeen euros (fun _ ↦ 1) = 1 ∧
    rangeSeen (fun j m ↦ 100 * euros j m + 1) (fun _ ↦ 1) = 100 ∧
    indexArm (scaledIndex b β rangeSeen (fun j m ↦ 100 * euros j m + 1)) =
      indexArm (scaledIndex b β rangeSeen euros) := by
  have hr : rangeSeen euros (fun _ ↦ 1) = 1 := by
    have hne : (univ.sigma fun _ : Fin 2 ↦ range 1).Nonempty := ⟨⟨0, 0⟩, by simp⟩
    simp only [rangeSeen, hne, ↓reduceDIte]
    have hsup : (univ.sigma fun _ : Fin 2 ↦ range 1).sup' hne (fun p ↦ euros p.1 p.2) = 1 := by
      refine le_antisymm (sup'_le _ _ fun p _ ↦ ?_) (le_sup'_of_le _ (b := ⟨0, 0⟩) (by simp) ?_)
      · simp only [euros]; split_ifs <;> norm_num
      · simp [euros]
    have hinf : (univ.sigma fun _ : Fin 2 ↦ range 1).inf' hne (fun p ↦ euros p.1 p.2) = 0 := by
      refine le_antisymm (inf'_le_of_le _ (b := ⟨1, 0⟩) (by simp) ?_) (le_inf' _ _ fun p _ ↦ ?_)
      · simp [euros]
      · simp only [euros]; split_ifs <;> norm_num
    rw [hsup, hinf]
    norm_num
  obtain ⟨h1, -, h3⟩ := range_rule_unit_free b β euros (c := 100) (by norm_num) 1
  exact ⟨hr, by rw [h1, hr]; norm_num, h3⟩

/-- **When both arms always pay `5`, the range seen is `0`. The least-index run of the range rule
plays the first arm from round `2` on, while the least-index run with bonus `1/s` plays the second
arm in round `3`.** The claim about the range rule holds for every bonus and every constant. -/
theorem equal_rewards_first_arm (b : ℕ → ℕ → ℝ) (β : ℝ) :
    (∀ t, 2 ≤ t → indexArm (scaledIndex b β rangeSeen (fun (_ : Fin 2) _ ↦ (5 : ℝ))) t = 0) ∧
    indexArm (bonusIndex invBonus 1 (fun (_ : Fin 2) _ ↦ (5 : ℝ))) 3 = 1 := by
  constructor
  · intro t ht
    set ι := scaledIndex b β rangeSeen (fun (_ : Fin 2) _ ↦ (5 : ℝ))
    have hr : ∀ N, rangeSeen (fun (_ : Fin 2) _ ↦ (5 : ℝ)) N = 0 := by
      intro N
      unfold rangeSeen
      split_ifs with hne
      · rw [sup'_const, inf'_const, sub_self]
      · rfl
    have hpos : ∀ j, Nat.count (indexArm ι · = j) t ≠ 0 := by
      intro j
      have h1 := (isIndexRun_indexArm ι).1 j
      have h2 := Nat.count_monotone (indexArm ι · = j) ht
      omega
    have hval : ∀ j, ι t (fun j ↦ Nat.count (indexArm ι · = j) t) j = 5 := by
      intro j
      have hp : (Nat.count (indexArm ι · = j) t : ℝ) ≠ 0 := by exact_mod_cast hpos j
      simp only [ι, scaledIndex, hr, mul_zero, zero_mul, add_zero, sum_const, card_range,
        nsmul_eq_mul]
      field_simp
      exact div_self hp
    exact indexArm_eq_of_least ι ht (fun k ↦ by rw [hval, hval]) (fun k _ ↦ Fin.zero_le k)
  · set ι := bonusIndex invBonus 1 (fun (_ : Fin 2) _ ↦ (5 : ℝ))
    have h0 : indexArm ι 0 = 0 := indexArm_of_lt ι (by norm_num)
    have h1 : indexArm ι 1 = 1 := indexArm_of_lt ι (by norm_num)
    have hc2 : ∀ j : Fin 2, Nat.count (indexArm ι · = j) 2 = 1 := fun j ↦ by
      fin_cases j <;> simp [Nat.count_succ, h0, h1]
    have h2 : indexArm ι 2 = 0 := by
      refine indexArm_eq_of_least ι le_rfl (fun k ↦ ?_) (fun k _ ↦ Fin.zero_le k)
      simp only [ι, bonusIndex, hc2]
      rfl
    have hc : ∀ j : Fin 2, Nat.count (indexArm ι · = j) 3 = if j = 0 then 2 else 1 := fun j ↦ by
      fin_cases j <;> simp [Nat.count_succ, h0, h1, h2]
    refine indexArm_eq_of_forall_lt ι (by norm_num) fun k hk ↦ ?_
    have hk1 : k = 0 := by fin_cases k <;> simp_all
    subst hk1
    simp only [ι, bonusIndex, hc]
    simp [invBonus]
    norm_num

/-- **For the horizon `n = K` the condition of the theorem on equal plays is empty, and up to
round `K` the counts of the least-index run differ by at most one.** For rewards `x` in `[0, 1]`
with the unit `1` and any zero point `d`, every bonus and every constant. -/
theorem horizon_K {K : ℕ} [NeZero K] (b : ℕ → ℕ → ℝ) (β : ℝ) {x : Fin K → ℕ → ℝ}
    (hx : ∀ j m, 0 ≤ x j m ∧ x j m ≤ 1) (d : ℝ) :
    ∀ t ≤ K, ∀ i j,
      Nat.count (indexArm (bonusIndex b β (fun j m ↦ 1 * x j m + d)) · = i) t ≤
        Nat.count (indexArm (bonusIndex b β (fun j m ↦ 1 * x j m + d)) · = j) t + 1 :=
  fun t ht ↦ ((small_rewards_equal_plays b β hx one_pos d (n := K)
    (fun _ _ hKt htn _ _ ↦ absurd htn (not_lt.mpr hKt)) (isIndexRun_indexArm _)) t ht).1

-- The bonus of UCB1.
@[nolint docBlame]
noncomputable def ucbBonus : ℕ → ℕ → ℝ := fun t N ↦ √(2 * log t / N)

/-- **The runs of UCB1 are the runs of the rule with the bonus `√(2 log t/s)` and `β = 1`.** -/
theorem ucb1_runs {K : ℕ} (x : Fin K → ℕ → ℝ) (A : ℕ → Fin K) :
    IsUCB1Run x A ↔ IsIndexRun (bonusIndex ucbBonus 1 x) A := by
  simp [IsUCB1Run, IsIndexRun, ucb1Index, bonusIndex, ucbBonus]

/-- **The least-index run of UCB1 is the least-index run of the rule with the bonus
`√(2 log t/s)` and `β = 1`.** -/
theorem ucb1Arm_eq {K : ℕ} [NeZero K] (x : Fin K → ℕ → ℝ) :
    ucb1Arm x = indexArm (bonusIndex ucbBonus 1 x) := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  rw [ucb1Arm.eq_1, indexArm.eq_1]
  by_cases ht : t < K
  · simp [ht]
  · rw [dite_eq_right ht, dite_eq_right ht]
    have hc : (fun j ↦ ((range t).attach.filter fun u ↦ ucb1Arm x u.1 = j).card) =
        fun j ↦ ((range t).attach.filter fun u ↦ indexArm (bonusIndex ucbBonus 1 x) u.1 = j).card
        := by
      funext j
      congr 1
      exact filter_congr fun u _ ↦ by rw [ih u.1 (mem_range.mp u.2)]
    rw [hc]
    congr 2
    funext j
    simp [ucb1Index, bonusIndex, ucbBonus]

/-- **The least-index run of UCB1 on rewards in cents is the least-index run of the rule with the
bonus `√(2 log t/s)` and `β = 1/100` on the same rewards in euros.** -/
theorem ucb1_in_cents {K : ℕ} [NeZero K] (x : Fin K → ℕ → ℝ) :
    ucb1Arm (fun j m ↦ 100 * x j m + 0) = indexArm (bonusIndex ucbBonus (1 / 100) x) := by
  rw [ucb1Arm_eq]
  exact (unit_is_exploration_constant ucbBonus 1 x (by norm_num) 0).2.2.1

/-- **UCB1 on two arms with rewards in `[0, 1/20]` gives the arms play counts within one up to
round `4`.** Here `2 c n^{3/2} = 2 · (1/20) · 8 < 1 = β`. -/
theorem ucb1_equal_plays {x : Fin 2 → ℕ → ℝ} (hx : ∀ j m, 0 ≤ x j m ∧ x j m ≤ 1) :
    ∀ t ≤ 4, ∀ i j,
      Nat.count (ucb1Arm (fun j m ↦ 1 / 20 * x j m + 0) · = i) t ≤
        Nat.count (ucb1Arm (fun j m ↦ 1 / 20 * x j m + 0) · = j) t + 1 := by
  rw [ucb1Arm_eq]
  refine (ucb_bonus_regimes.2.1 hx (by norm_num) 0 1 4 le_rfl ?_ (isIndexRun_indexArm _))
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast
  rw [h4]
  norm_num

/-- **UCB1 on two arms with whole-number rewards times `100` plays an arm of largest average in
rounds `2` and `3`.** Here `β √(2 log n) n² ≤ 3 · 16 < 100` for `β = 1` and `n = 4`. -/
theorem ucb1_greedy (x : Fin 2 → ℕ → ℤ) :
    ∀ t, 2 ≤ t → t < 4 → ∀ j,
      (∑ m ∈ range (Nat.count (ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0) · = j) t),
          (x j m : ℝ)) / Nat.count (ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0) · = j) t ≤
        (∑ m ∈ range (Nat.count (ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0) · =
            ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0) t) t),
          (x (ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0) t) m : ℝ)) /
          Nat.count (ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0) · =
            ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0) t) t := by
  have hrun := (ucb1_runs _ _).mp (isUCB1Run_ucb1Arm (fun j m ↦ 100 * (x j m : ℝ) + 0))
  refine ucb_bonus_regimes.2.2 x (by norm_num) 0 1 4 zero_le_one ?_ hrun
  have hlog : log (4 : ℝ) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hs : √(2 * log (4 : ℝ)) ≤ 3 := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  push_cast
  nlinarith

end CSLibExtTest.MachineLearning.Bandit.UnitOfRewards
