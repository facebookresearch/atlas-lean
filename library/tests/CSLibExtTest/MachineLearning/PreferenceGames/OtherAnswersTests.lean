/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.OtherAnswers

/-!
# Tests for answers that a von Neumann winner does not need

* The example with three answers $a, b, c$: $P(a, b) = P(a, c) = 3/5$ and $P(b, c) = 1$. The mean
  win rates are $11/20$ and $9/20$ on $\{a, b\}$, and $17/30$, $19/30$ and $3/10$ on $\{a, b, c\}$;
  the point mass at $a$ is the only von Neumann winner in both cases. Removing $c$, which the
  winner does not use, keeps it a winner, and adding $c$ back keeps it the only one.
* A cycle of three answers, each preferred to the next with probability $1$, and a fourth answer
  that the uniform law on the cycle beats with probability $3/5$: the uniform law is a winner on
  the cycle and on the four answers, and every winner on the four answers gives probability $0$ to
  the fourth one.
* The whole set of answers: the condition on the other answers is empty.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.PreferenceGame.Unregularized
  Cslib.MachineLearning.PreferenceGame.OtherAnswers

namespace CSLibExtTest.MachineLearning.PreferenceGames.OtherAnswers

/-! ### The example of the mean win rate -/

-- The preference of the example, on the answers `a = 0`, `b = 1` and `c = 2`.
private noncomputable def P₃ : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 3 / 5, 3 / 5], ![2 / 5, 1 / 2, 1], ![2 / 5, 0, 1 / 2]]

private theorem hP₃ : ∀ y y', P₃ y y' + P₃ y' y = 1 := by
  intro y y'
  fin_cases y <;> fin_cases y' <;> norm_num [P₃]

-- The mean win rates and the von Neumann winners.
example :
    meanWinRate (fun a b : ({0, 1} : Finset (Fin 3)) => P₃ a b) ⟨0, by simp⟩ = 11 / 20 ∧
    meanWinRate (fun a b : ({0, 1} : Finset (Fin 3)) => P₃ a b) ⟨1, by simp⟩ = 9 / 20 ∧
    meanWinRate P₃ 0 = 17 / 30 ∧ meanWinRate P₃ 1 = 19 / 30 ∧ meanWinRate P₃ 2 = 3 / 10 ∧
    ∀ π, IsVonNeumannWinner P₃ π ↔ π = PMF.pure 0 := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, -, h7⟩ :=
    meanWinRate_changes hP₃ (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃])
  exact ⟨h1, h2, h3, h4, h5, h7⟩

-- Removing `c`, which the winner does not use: the point mass at `a` is a winner on `{a, b}`.
example : IsVonNeumannWinner (fun a b : ({0, 1} : Finset (Fin 3)) => P₃ a b)
    (PMF.pure ⟨0, by simp⟩) := by
  have hw : IsVonNeumannWinner P₃ ((PMF.pure (⟨0, by simp⟩ : ({0, 1} : Finset (Fin 3)))).map
      Subtype.val) := by
    rw [PMF.pure_map]
    exact ((meanWinRate_changes hP₃ (by norm_num [P₃]) (by norm_num [P₃])
      (by norm_num [P₃])).2.2.2.2.2.2.2.2 _).2 rfl
  exact ((isVonNeumannWinner_map_val P₃ {0, 1} _).1.1 hw).1

-- Adding `c` back: `a` beats `c` with probability `3/5 > 1/2`, so the point mass at `a` stays the
-- only von Neumann winner.
example (ρ : PMF (Fin 3)) : IsVonNeumannWinner P₃ ρ ↔
    ρ = (PMF.pure (⟨0, by simp⟩ : ({0, 1} : Finset (Fin 3)))).map Subtype.val := by
  have huniq := (meanWinRate_changes hP₃ (by norm_num [P₃]) (by norm_num [P₃])
    (by norm_num [P₃])).2.2.2.2.2.2.2.1
  refine (isVonNeumannWinner_map_val P₃ {0, 1} _).2.2 hP₃ huniq (fun z hz => ?_) ρ
  fin_cases z
  · simp at hz
  · simp at hz
  · rw [Finset.sum_eq_single ⟨0, by simp⟩ (fun b _ hb => by simp [PMF.pure_apply, hb])
      (by simp)]
    norm_num [P₃]

/-! ### A cycle and a fourth answer -/

-- Three answers in a cycle, each preferred to the next with probability `1`, and a fourth answer
-- that each of them beats with probability `3/5`.
private noncomputable def P₄ : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 2, 1, 0, 3 / 5], ![0, 1 / 2, 1, 3 / 5], ![1, 0, 1 / 2, 3 / 5],
    ![2 / 5, 2 / 5, 2 / 5, 1 / 2]]

private theorem hP₄ : ∀ y y', P₄ y y' + P₄ y' y = 1 := by
  intro y y'
  fin_cases y <;> fin_cases y' <;> norm_num [P₄]

-- The cycle.
private def C : Finset (Fin 4) := {0, 1, 2}

private theorem card_C : Fintype.card C = 3 := by
  rw [Fintype.card_coe]; rfl

-- The uniform law on the cycle.
private noncomputable def σ : PMF C :=
  PMF.ofFintype (fun _ => 3⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, card_C, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private theorem σ_apply (a : C) : (σ a).toReal = 1 / 3 := by
  simp [σ, PMF.ofFintype_apply]

-- The sum of `f a` over the cycle, for every function `f` of the answers.
private theorem sum_C (f : Fin 4 → ℝ) : ∑ a : C, f a = f 0 + f 1 + f 2 := by
  rw [Finset.sum_coe_sort C f, C, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    add_assoc]

-- The uniform law on the cycle is a von Neumann winner on the cycle.
private theorem σ_winner : IsVonNeumannWinner (fun a b : C => P₄ a b) σ := by
  rw [isVonNeumannWinner_iff_forall_pure]
  intro y
  simp only [σ_apply]
  rw [sum_C (fun a => 1 / 3 * P₄ a y)]
  obtain ⟨v, hv⟩ := y
  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> norm_num [P₄]

-- It is a winner on the four answers, and every winner gives probability `0` to the fourth one.
example : IsVonNeumannWinner P₄ (σ.map Subtype.val) ∧
    ∀ ρ, IsVonNeumannWinner P₄ ρ → ρ 3 = 0 := by
  have hz : ∀ z ∉ C, z = 3 := fun z hz => by
    fin_cases z <;> simp [C] at hz ⊢
  have hval : ∑ a : C, (σ a).toReal * P₄ a 3 = 3 / 5 := by
    simp only [σ_apply]
    rw [sum_C (fun a => 1 / 3 * P₄ a 3)]
    norm_num [P₄]
  obtain ⟨h1, h2, -⟩ := isVonNeumannWinner_map_val P₄ C σ
  refine ⟨h1.2 ⟨σ_winner, fun z hzC => ?_⟩, fun ρ hρ => ?_⟩
  · rw [hz z hzC, hval]; norm_num
  · refine h2 hP₄ σ_winner (fun z hzC => ?_) ρ hρ 3 (by decide)
    rw [hz z hzC, hval]; norm_num

/-! ### The whole set of answers -/

-- With all the answers, the condition on the other answers is empty.
example (P : Fin 3 → Fin 3 → ℝ) (τ : PMF (Finset.univ : Finset (Fin 3))) :
    IsVonNeumannWinner P (τ.map Subtype.val) ↔
      IsVonNeumannWinner (fun a b : (Finset.univ : Finset (Fin 3)) => P a b) τ := by
  rw [(isVonNeumannWinner_map_val P Finset.univ τ).1]
  exact ⟨fun h => h.1, fun h => ⟨h, fun z hz => absurd (Finset.mem_univ z) hz⟩⟩

end CSLibExtTest.MachineLearning.PreferenceGames.OtherAnswers
