/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.SlidingWindowUCB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for sliding-window optimism

* Laws that do not change and the window `τ = n`: no change of the means, and the bound on the plays
  of a bad arm reads `2 (6 log n / Δ² + 1) + 2`.
* One arm: no round has a positive gap, so no bad play and no dynamic regret.
* The window `τ = 1`: every arm but the one of the last round has index `+∞`, and with two or more
  arms a sliding-window UCB policy never plays an arm in two consecutive rounds.
* Two arms that swap their means once, in 4 rounds: one change, and with `τ = 2`, `Δ = 1` the bound
  on the plays of a bad arm reads `3 (6 log 4 + 1) + 4`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.SlidingWindowUCB

open Cslib.MachineLearning.Bandit.SlidingWindowUCB Finset Real

/-- **If the laws of the states do not change and the window is the whole horizon $\tau = n \ge 2$,
there is no change of the means, and the sliding-window UCB policy plays an arm in rounds where it
is worse than the best arm by at least $\Delta > 0$ at most $2 (6 \log n / \Delta^2 + 1) + 2$ times
on average.** -/
theorem constant_laws_full_window {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {n : ℕ} (hn : 2 ≤ n) {q₀ : α → ℝ} (hq0 : ∀ a, 0 ≤ q₀ a) (hq1 : ∑ a, q₀ a = 1)
    {r : α → ι → ℝ} (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1) (i : ι) {Δ : ℝ} (hΔ : 0 < Δ) :
    changes (fun _ : Fin n => q₀) r = 0 ∧
      ∑ ω : Fin n → α, (∏ t, q₀ (ω t)) * ((range n).filter fun t =>
        slidingWindowUCB n r t ω = i ∧ Δ ≤ gap (fun _ : Fin n => q₀) r t i).card ≤
        2 * (6 * log n / Δ ^ 2 + 1) + 2 := by
  have hF : (Ico 1 n).filter (fun u => mean (fun _ : Fin n => q₀) r u ≠
      mean (fun _ : Fin n => q₀) r (u - 1)) = ∅ := by
    rw [filter_eq_empty_iff]
    intro u hu hne
    rw [mem_Ico] at hu
    apply hne
    funext j
    simp only [mean, show u < n from hu.2, show u - 1 < n by omega, ↓reduceDIte]
  have hch : changes (fun _ : Fin n => q₀) r = 0 := by
    calc changes (fun _ : Fin n => q₀) r = ((Ico 1 n).filter (fun u =>
          mean (fun _ : Fin n => q₀) r u ≠ mean (fun _ : Fin n => q₀) r (u - 1))).card := by
          unfold changes; congr
      _ = 0 := by rw [hF, card_empty]
  refine ⟨hch, ?_⟩
  have h := badPlays_le (q := fun _ : Fin n => q₀) (fun _ => hq0) (fun _ => hq1) hr
    (by omega : 1 ≤ n) hn (isSlidingWindowUCB_slidingWindowUCB n r) i hΔ
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [hch, div_self hn0] at h
  norm_num at h
  linarith

/-- **With a single arm no round has a positive gap: for every policy and every $\Delta > 0$ there
is no round in which the arm is worse than the best arm by $\Delta$, and the dynamic regret is
$0$.** -/
theorem one_arm {α : Type*} [Fintype α] {n : ℕ} (q : Fin n → α → ℝ) (r : α → Unit → ℝ)
    (A : ℕ → (Fin n → α) → Unit) (ω : Fin n → α) {Δ : ℝ} (hΔ : 0 < Δ) :
    ((range n).filter fun t => A t ω = () ∧ Δ ≤ gap q r t ()).card = 0 ∧
      ∑ t ∈ range n, gap q r t (A t ω) = 0 := by
  have hg : ∀ t j, gap q r t j = 0 := by
    intro t j
    simp [gap, maxMean]
  refine ⟨?_, by simp [hg]⟩
  rw [card_eq_zero, filter_eq_empty_iff]
  intro t _ h
  rw [hg] at h
  linarith [h.2]

/-- **With the window $\tau = 1$, in round $t + 1$ every arm other than the arm of round $t$ has
index $+\infty$, and if there are at least two arms a sliding-window UCB policy never plays the same
arm in two consecutive rounds.** -/
theorem window_one {α ι : Type*} [DecidableEq ι] {n : ℕ} {r : α → ι → ℝ}
    {A : ℕ → (Fin n → α) → ι} (hA : IsSlidingWindowUCB 1 r A) (ω : Fin n → α) (t : ℕ) :
    (∀ j, j ≠ A t ω → ucbIndex 1 r (fun s => A s ω) ω (t + 1) j = ⊤) ∧
      ((∃ j, j ≠ A t ω) → A (t + 1) ω ≠ A t ω) := by
  have hcount : ∀ j, windowCount 1 (fun s => A s ω) (t + 1) j = if A t ω = j then 1 else 0 := by
    intro j
    simp only [windowCount, Nat.add_sub_cancel, Nat.Ico_succ_singleton, filter_singleton]
    split_ifs <;> simp
  have htop : ∀ j, j ≠ A t ω → ucbIndex 1 r (fun s => A s ω) ω (t + 1) j = ⊤ := by
    intro j hj
    rw [ucbIndex, hcount, ite_eq_right (show ¬ (A t ω = j) from fun h => hj h.symm)]
    simp
  refine ⟨htop, fun ⟨j, hj⟩ hsame => ?_⟩
  have hopt := hA.optimistic (t + 1) ω j
  rw [htop j hj, top_le_iff, hsame, ucbIndex, hcount, ite_eq_left rfl] at hopt
  simp at hopt

/-- The rewards of two arms: arm `i` pays `1` in state `i` and `0` otherwise. -/
noncomputable def swapReward : Fin 2 → Fin 2 → ℝ := fun a i => if a = i then 1 else 0

/-- The laws of 4 rounds: state `0` in rounds `0, 1` and state `1` in rounds `2, 3`. -/
noncomputable def swapLaw : Fin 4 → Fin 2 → ℝ :=
  fun t a => if (t : ℕ) < 2 then (if a = 0 then 1 else 0) else (if a = 1 then 1 else 0)

/-- **The means of the two arms are $(1, 0)$ in rounds $0, 1$ and $(0, 1)$ in rounds $2, 3$.** -/
theorem mean_swap (u : ℕ) (i : Fin 2) :
    mean swapLaw swapReward u i =
      if u < 4 then (if u < 2 then swapReward 0 i else swapReward 1 i) else 0 := by
  unfold mean
  fin_cases i <;> by_cases h4 : u < 4 <;> by_cases h2 : u < 2 <;>
    simp [swapLaw, swapReward, h4, h2]

/-- **Two arms that swap their means once in $4$ rounds: the means change once, the arm $0$ has gap
$1$ in rounds $2, 3$, and with $\tau = 2$ and $\Delta = 1$ the sliding-window UCB policy plays arm
$0$ in these rounds at most $3 (6 \log 4 + 1) + 4$ times on average.** -/
theorem two_arms_swap :
    changes swapLaw swapReward = 1 ∧ gap swapLaw swapReward 2 0 = 1 ∧
      gap swapLaw swapReward 3 0 = 1 ∧
      ∑ ω, (∏ t, swapLaw t (ω t)) * ((range 4).filter fun t =>
        slidingWindowUCB 2 swapReward t ω = 0 ∧ 1 ≤ gap swapLaw swapReward t 0).card ≤
        3 * (6 * log 4 + 1) + 4 := by
  have hF : (Ico 1 4).filter (fun u => mean swapLaw swapReward u ≠
      mean swapLaw swapReward (u - 1)) = {2} := by
    ext u
    simp only [mem_filter, mem_Ico, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h4⟩, hne⟩
      interval_cases u
      · exact absurd (funext fun i => by simp [mean_swap]) hne
      · rfl
      · exact absurd (funext fun i => by simp [mean_swap]) hne
    · rintro rfl
      refine ⟨by norm_num, fun h => ?_⟩
      have := congrFun h 0
      simp [mean_swap, swapReward] at this
  have hch : changes swapLaw swapReward = 1 := by
    calc changes swapLaw swapReward = ((Ico 1 4).filter (fun u => mean swapLaw swapReward u ≠
          mean swapLaw swapReward (u - 1))).card := by unfold changes; congr
      _ = 1 := by rw [hF, card_singleton]
  have hgap : ∀ u, 2 ≤ u → u < 4 → gap swapLaw swapReward u 0 = 1 := by
    intro u h2 h4
    have hm : ∀ j, mean swapLaw swapReward u j = swapReward 1 j := fun j => by
      rw [mean_swap]; simp [h4, show ¬ u < 2 by omega]
    have hmax : maxMean swapLaw swapReward u = 1 := by
      refine le_antisymm (sup'_le _ _ fun j _ => ?_) ?_
      · rw [hm]; unfold swapReward; split_ifs <;> norm_num
      · calc (1 : ℝ) = mean swapLaw swapReward u 1 := by rw [hm]; simp [swapReward]
          _ ≤ maxMean swapLaw swapReward u := le_sup' (mean swapLaw swapReward u) (mem_univ 1)
    rw [gap, hmax, hm]
    simp [swapReward]
  refine ⟨hch, hgap 2 le_rfl (by norm_num), hgap 3 (by norm_num) (by norm_num), ?_⟩
  have hq0 : ∀ t a, 0 ≤ swapLaw t a := fun t a => by
    unfold swapLaw; split_ifs <;> norm_num
  have hq1 : ∀ t, ∑ a, swapLaw t a = 1 := fun t => by
    unfold swapLaw; split_ifs <;> simp
  have hr : ∀ a i, swapReward a i ∈ Set.Icc (0 : ℝ) 1 := fun a i => by
    unfold swapReward; split_ifs <;> norm_num
  have h := badPlays_le hq0 hq1 hr (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 4)
    (isSlidingWindowUCB_slidingWindowUCB 2 swapReward) 0 (by norm_num : (0 : ℝ) < 1)
  rw [hch] at h
  norm_num at h ⊢
  linarith

end CSLibExtTest.MachineLearning.Bandit.SlidingWindowUCB
