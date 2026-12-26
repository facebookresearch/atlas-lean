/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.PastObservations
import Batteries.Data.List.Count
import Mathlib.Order.WithBot
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Tests for past observations in a bandit

* `warmRun`, `isWarmRun_warmRun`: the greedy rule, which plays an arm with no known reward if
  there is one and otherwise an arm of largest index, the first one chosen among the maximizers,
  gives a run of the strategy for every number of arms `K ≥ 1`, every stack, every number of past
  observations and every `c`. So the hypothesis on the run in the first theorem holds.
* `goodData_const`: on stacks whose rewards equal the means, the data are good for every `c ≥ 0`.
* With two arms of means `1/2` and `0` and `c = 1`, so that `4 c² / Δ² = 16` for the second arm:
  with `1` and `10` past observations, the second arm is pulled at most `7` times in every
  number of rounds (`pulls_ten`); with `1` and `17`, it is never pulled (`never_seventeen`).
* With two arms whose rewards are independent fair coins, all the hypotheses of the second theorem
  hold, and the data fail to be good with probability at most `δ` (`coins_good_data`).
-/

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit.PastObservations

namespace CSLibExtTest.MachineLearning.Bandit.PastObservations

variable {K : ℕ}

/-! ### A run exists -/

section Run

variable [NeZero K] (x : Fin K → ℕ → ℝ) (m : Fin K → ℕ) (c : ℝ)

-- The key of an arm after the list `L` of the earlier arms: `⊤` when no reward of it is known,
-- else its index.
noncomputable def key (L : List (Fin K)) (a : Fin K) : WithTop ℝ :=
  if m a + L.count a = 0 then ⊤ else
    ((stackMean x a (m a + L.count a) + c / √((m a + L.count a : ℕ) : ℝ) : ℝ) : WithTop ℝ)

-- The arm chosen after the list `L` of the earlier arms: one of largest key.
noncomputable def nextArm (L : List (Fin K)) : Fin K :=
  (univ.exists_max_image (key x m c L) univ_nonempty).choose

theorem nextArm_spec (L : List (Fin K)) (a : Fin K) :
    key x m c L a ≤ key x m c L (nextArm x m c L) :=
  (univ.exists_max_image (key x m c L) univ_nonempty).choose_spec.2 a (mem_univ a)

-- The lists of the arms of the first `t` rounds.
noncomputable def arms : ℕ → List (Fin K)
  | 0 => []
  | t + 1 => arms t ++ [nextArm x m c (arms t)]

-- A run with the greedy rule: at round `t`, the arm of largest key after the first `t` rounds.
noncomputable def warmRun (t : ℕ) : Fin K :=
  nextArm x m c (arms x m c t)

theorem count_arms (a : Fin K) (t : ℕ) :
    (arms x m c t).count a = Nat.count (warmRun x m c · = a) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [arms, List.count_append, List.count_singleton', Nat.count_succ, ih]
    rfl

-- The greedy rule gives a run.
theorem isWarmRun_warmRun : IsWarmRun x m c (warmRun x m c) := by
  intro t
  set L := arms x m c t
  have hk : ∀ a, known m (warmRun x m c) a t = m a + L.count a := fun a => by
    rw [known, count_arms]
  have hspec := nextArm_spec x m c L
  set j := warmRun x m c t
  have hj : nextArm x m c L = j := rfl
  rw [hj] at hspec
  by_cases h0 : known m (warmRun x m c) j t = 0
  · exact Or.inl h0
  · right
    have hfin : key x m c L j = ((warmIndex x m c (warmRun x m c) j t : ℝ) : WithTop ℝ) := by
      rw [key, ← hk j, ite_eq_right h0, warmIndex]
    have hall : ∀ a, 1 ≤ known m (warmRun x m c) a t := by
      intro a
      by_contra ha
      have ha0 : known m (warmRun x m c) a t = 0 := by omega
      have h1 := hspec a
      rw [key, ← hk a, ite_eq_left ha0, hfin] at h1
      exact WithTop.not_top_le_coe _ h1
    refine ⟨hall, fun a => ?_⟩
    have h1 := hspec a
    have ha0 : known m (warmRun x m c) a t ≠ 0 := by have := hall a; omega
    rw [hfin, key, ← hk a, ite_eq_right ha0] at h1
    exact WithTop.coe_le_coe.mp h1

end Run

/-! ### Two arms -/

-- The means of the two arms.
noncomputable def means : Fin 2 → ℝ := ![1 / 2, 0]

-- Stacks whose rewards equal the means.
noncomputable def constStack : Fin 2 → ℕ → ℝ := fun a _ => means a

theorem stackMean_const (a : Fin 2) {n : ℕ} (hn : 1 ≤ n) : stackMean constStack a n = means a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [stackMean]
  simp only [constStack, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem goodData_const (m : Fin 2 → ℕ) {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    GoodData constStack means m c T := by
  intro a n hn _
  rw [stackMean_const a hn, sub_self, abs_zero]
  positivity

theorem best_arm : ∀ a, means a ≤ means 0 := by
  intro a
  fin_cases a <;> norm_num [means]

theorem bound_value : 4 * (1 : ℝ) ^ 2 / (means 0 - means 1) ^ 2 = 16 := by
  norm_num [means]

theorem pulls_ten (T : ℕ) :
    Nat.count (warmRun constStack ![1, 10] 1 · = 1) T ≤ 7 := by
  have h := ((past_observations_pulls (isWarmRun_warmRun constStack ![1, 10] 1) best_arm
    (goodData_const ![1, 10] zero_le_one T)).1 1 (by norm_num [means])).1
  rw [bound_value] at h
  have h' : (Nat.count (warmRun constStack ![1, 10] 1 · = 1) T : ℝ) ≤ 7 := by
    refine h.trans ?_
    norm_num
  exact_mod_cast h'

theorem never_seventeen (T : ℕ) :
    Nat.count (warmRun constStack ![1, 17] 1 · = 1) T = 0 := by
  refine ((past_observations_pulls (isWarmRun_warmRun constStack ![1, 17] 1) best_arm
    (goodData_const ![1, 17] zero_le_one T)).1 1 (by norm_num [means])).2 ?_
  rw [bound_value]
  norm_num

/-! ### Fair coins -/

-- A fair coin.
noncomputable def fair : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure fair :=
  ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

-- Independent fair coins, one for each reward of the two stacks.
noncomputable def coins : Measure (Fin 2 × ℕ → Bool) :=
  Measure.infinitePi fun _ => fair

-- The stacks: the reward is `1` when the coin shows `true`, and `0` otherwise.
noncomputable def coinStack (ω : Fin 2 × ℕ → Bool) (a : Fin 2) (j : ℕ) : ℝ :=
  if ω (a, j) then 1 else 0

theorem coins_good_data (m : Fin 2 → ℕ) (T : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    coins.real {ω | ¬ GoodData (coinStack ω) (fun _ => 1 / 2) m
      (√(Real.log (2 * (((2 : ℕ) : ℝ) * T + ∑ a, (m a : ℝ)) / δ) / 2)) T} ≤ δ := by
  have hf : Measurable fun b : Bool => (if b then (1 : ℝ) else 0) := measurable_of_countable _
  refine (past_observations_good_data (P := coins) (X := coinStack)
    (fun a j => hf.comp (measurable_pi_apply (a, j))) (fun a => ?_)
    (fun a j => Filter.Eventually.of_forall fun ω => ?_) (fun a j => ?_) m T).2 δ hδ hδ1
  · have h : iIndepFun (fun (i : Fin 2 × ℕ) (ω : Fin 2 × ℕ → Bool) =>
        (if ω i then (1 : ℝ) else 0)) coins := iIndepFun_infinitePi (fun _ => hf)
    exact h.precomp (g := fun j => (a, j)) fun i j hij => (Prod.mk.inj hij).2
  · unfold coinStack
    split_ifs <;> norm_num
  · have h := (measurePreserving_eval_infinitePi (fun _ : Fin 2 × ℕ => fair) (a, j)).map_eq
    have h1 : ∫ ω, coinStack ω a j ∂coins = ∫ b, (if b then (1 : ℝ) else 0) ∂fair := by
      rw [← h, integral_map (measurable_pi_apply _).aemeasurable hf.aestronglyMeasurable]
      rfl
    rw [h1, fair, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp

end CSLibExtTest.MachineLearning.Bandit.PastObservations
