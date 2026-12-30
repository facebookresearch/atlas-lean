/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PreferenceGames.EveryGroupOfRaters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for what a mixture guarantees to every group of raters

* One group: the pooled preference is the preference of the group, a von Neumann winner of it
  wins at least half of the comparisons against every answer, and drawing the group first gives
  back its winner.
* Two groups of weight $1/2$ with opposite sure preferences on two answers: the bound for each
  group is $0$, and the point mass at the first answer, a von Neumann winner of the pooled
  preference, gives the second group the win rate $0$.
* A group of weight $3/5$: the bound is $1/6$, and it is the win rate of the group in an example.
* Three groups of weight $1/3$ with the three answers as their favorites: drawing the group first
  guarantees $1/6$ to every group, and no policy guarantees more to all of them.
* The example with the weight $2/5$ for the second group: the pooled win rate $23/50$.

Every hypothesis of the statements is proved.
-/

open Cslib.MachineLearning.PreferenceGame Unregularized EveryGroupOfRaters

namespace CSLibExtTest.MachineLearning.PreferenceGames.EveryGroupOfRaters

/-! ### One group -/

/-- **One group.** Let $Y$ be a finite set of answers, $P : Y \times Y \to \mathbb{R}$ a preference
with $P(y, y') \le 1$ for all $y, y'$, and $\pi$ a von Neumann winner of $P$. For a single group of
weight $1$ with the preference $P$, the pooled preference is $P$, the win rate of $\pi$ against
every answer is at least $1/2$, and drawing the group and then $\pi$ gives $\pi$. -/
theorem one_group {Y : Type*} [Fintype Y] (P : Y → Y → ℝ) (hle : ∀ y y', P y y' ≤ 1)
    (π : PMF Y) (hπ : IsVonNeumannWinner P π) :
    pooledPreference (PMF.pure ()) (fun _ => P) = P ∧
      (∀ y, 1 / 2 ≤ preference P π (PMF.pure y)) ∧
      (PMF.pure ()).bind (fun _ => π) = π := by
  have hpool : pooledPreference (PMF.pure ()) (fun _ => P) = P := by
    funext y y'
    simp [pooledPreference]
  refine ⟨hpool, fun y => ?_, PMF.pure_bind _ _⟩
  have h := (pooled_winner_guarantee (PMF.pure ()) (P := fun _ => P) (fun _ => hle)
    (hpool ▸ hπ) () y).2 (by simp)
  simp at h
  linarith

/-! ### Two groups of weight one half -/

-- The uniform weights of two groups.
noncomputable def halves : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

-- Each of the two groups has the weight `1/2`.
theorem halves_apply (k : Fin 2) : (halves k).toReal = 1 / 2 := by
  simp [halves, PMF.ofFintype_apply]

/-- **Two groups of weight $1/2$.** With two groups of weight $1/2$, the lower bound
$1 - 1/(2 w_i)$ is $0$ for both groups; when the first group surely prefers the answer $0$ to the
answer $1$ and the second group surely prefers $1$ to $0$, the point mass at $0$ is a von Neumann
winner of the pooled preference and gives the second group the win rate $0$ against the answer
$1$. -/
theorem half_weights :
    (∀ k, 1 - 1 / (2 * (halves k).toReal) = 0) ∧
      IsVonNeumannWinner (pooledPreference halves
        (twoAnswerPreference fun k => if k = 0 then 1 else 0)) (PMF.pure 0) ∧
      preference (twoAnswerPreference (fun k => if k = (0 : Fin 2) then (1 : ℝ) else 0) 1)
        (PMF.pure 0) (PMF.pure 1) = 0 := by
  refine ⟨fun k => by rw [halves_apply]; norm_num, ?_, ?_⟩
  · rw [isVonNeumannWinner_iff_forall_pure]
    intro y
    fin_cases y <;>
      simp [pooledPreference, twoAnswerPreference, halves_apply, Fin.sum_univ_two]
  · rw [preference_pure_right, Fin.sum_univ_two]
    simp [twoAnswerPreference]

/-! ### A group of weight three fifths -/

-- Weights `3/5` and `2/5` of two groups.
noncomputable def threeFifths : PMF (Fin 2) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (if k = 0 then 3 / 5 else 2 / 5)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

-- The first group has the weight `3/5`.
theorem threeFifths_zero : (threeFifths 0).toReal = 3 / 5 := by
  simp only [threeFifths, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  norm_num

-- The second group has the weight `2/5`.
theorem threeFifths_one : (threeFifths 1).toReal = 2 / 5 := by
  simp only [threeFifths, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- **A group of weight $3/5$.** For a group of weight $3/5$, the lower bound $1 - 1/(2 w_i)$ is
$1/6$, and on two answers some preferences make $1/6$ the win rate of this group under a von Neumann
winner of the pooled preference. -/
theorem three_fifths_bound :
    1 - 1 / (2 * (threeFifths 0).toReal) = 1 / 6 ∧
      ∃ q : Fin 2 → ℝ, IsVonNeumannWinner (pooledPreference threeFifths (twoAnswerPreference q))
        (PMF.pure 0) ∧
        preference (twoAnswerPreference q 0) (PMF.pure 0) (PMF.pure 1) = 1 / 6 := by
  have hb : 1 - 1 / (2 * (threeFifths 0).toReal) = 1 / 6 := by
    rw [threeFifths_zero]
    norm_num
  obtain ⟨q, -, hwin, hrate⟩ := pooled_winner_guarantee_sharp threeFifths 0
    (by rw [threeFifths_zero]; norm_num)
  refine ⟨hb, q, hwin, ?_⟩
  rw [hrate, hb]
  norm_num

/-! ### Three groups with three different favorites -/

-- The group `k` surely prefers the answer `k` to the others and is indifferent between these.
noncomputable def favoritePreference (k y y' : Fin 3) : ℝ :=
  if y = y' then 1 / 2 else if y = k then 1 else if y' = k then 0 else 1 / 2

-- The uniform weights of three groups.
noncomputable def thirds : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 3)) (by
    rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

-- Each of the three groups has the weight `1/3`.
theorem thirds_apply (k : Fin 3) : (thirds k).toReal = 1 / 3 := by
  simp only [thirds, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (by norm_num)]

/-- **Three groups of weight $1/3$ with different favorites.** When three groups of weight $1/3$
each surely prefer their own answer among three to the two others and are indifferent between
these, drawing the group and then its favorite gives every group the win rate $1/6$ against its
favorite and at least $1/6$ against every answer, and no policy guarantees more than $1/6$ to all
three groups. -/
theorem three_equal_groups :
    (∀ k y, 1 / 6 ≤ preference (favoritePreference k) (thirds.bind PMF.pure) (PMF.pure y)) ∧
      (∀ k, preference (favoritePreference k) (thirds.bind PMF.pure) (PMF.pure k) = 1 / 6) ∧
      ∀ (π : PMF (Fin 3)) (c : ℝ),
        (∀ k y, c ≤ preference (favoritePreference k) π (PMF.pure y)) → c ≤ 1 / 6 := by
  have hsum : ∀ k y y', favoritePreference k y y' + favoritePreference k y' y = 1 := by
    intro k y y'
    fin_cases k <;> fin_cases y <;> fin_cases y' <;> norm_num [favoritePreference]
  have hfav : ∀ k y, y ≠ id k → favoritePreference k (id k) y = 1 := by
    intro k y hy
    simp only [id] at hy ⊢
    simp [favoritePreference, Ne.symm hy]
  have hind : ∀ k y y', y ≠ id k → y' ≠ id k → y ≠ y' → favoritePreference k y y' = 1 / 2 := by
    intro k y y' hy hy' hyy'
    simp only [id] at hy hy'
    simp [favoritePreference, hy, hy', hyy']
  obtain ⟨-, -, h3, -, h5, h6⟩ := different_favorites (P := favoritePreference) id hsum hfav hind
  have hρ : ∀ k, preference (favoritePreference k) (thirds.bind PMF.pure) (PMF.pure k) =
      1 / 6 := fun k => by
    have := h6 Function.injective_id thirds k
    simp only [id] at this
    rw [this, thirds_apply]
    norm_num
  refine ⟨fun k y => ?_, hρ, fun π c hc => ?_⟩
  · have := (mixture_of_group_winners thirds (P := favoritePreference) (fun k y y' => by
      fin_cases k <;> fin_cases y <;> fin_cases y' <;> norm_num [favoritePreference])).1
      PMF.pure (fun k => (different_favorites (P := favoritePreference) id hsum hfav hind).1 k)
      k y
    rw [thirds_apply] at this
    linarith
  · have := h5 Function.injective_id π c hc
    norm_num at this
    linarith

/-! ### The example with the weight two fifths -/

/-- **The example with the weights $3/5$ and $2/5$.** With the weights $3/5$ and $2/5$, drawing the
group and then its favorite wins $23/50$ of the pooled comparisons against the answer $0$, the point
mass at $0$ is the only von Neumann winner of the pooled preference, and it gives the second group
the win rate $0$ against the answer $1$. -/
theorem example_two_fifths :
    preference (pooledPreference threeFifths examplePreference)
      (threeFifths.bind fun k => PMF.pure k.castSucc) (PMF.pure 0) = 23 / 50 ∧
      (∀ π, IsVonNeumannWinner (pooledPreference threeFifths examplePreference) π ↔
        π = PMF.pure 0) ∧
      preference (examplePreference 1) (PMF.pure 0) (PMF.pure 1) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, h23, hunique⟩ := mixture_can_lose_pooled threeFifths
  exact ⟨h23 threeFifths_one, hunique (by rw [threeFifths_one]; norm_num)⟩

end CSLibExtTest.MachineLearning.PreferenceGames.EveryGroupOfRaters
