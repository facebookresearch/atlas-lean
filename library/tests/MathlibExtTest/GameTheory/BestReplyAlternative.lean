/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.BestReplyAlternative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.GameTheory.BestReplyAlternative`

The row payoffs `(3, 0)`, `(0, 3)` and `(c, c)` against two states: for `c = 1` the third row is
strictly dominated by the half-half mixture of the first two but by no pure row, so it is never a
best response and lies in no `LemkeHowsonWanted.bestResponses₁`; at the tie `c = 3/2` the mixture
only matches it, and the third row is a best response to the uniform belief. A two-player game
checks the bridge: an opponent restriction can create domination, a support restriction on the
dominating mixture can remove it, and point-mass beliefs give pure best responses and
non-responses.
-/

open Convexity MathlibExt.GameTheory

namespace BestReplyAlternativeTest

open BestReplyAlternative

/-- The half-half probability vector on the first two indices. -/
noncomputable def half {k : ℕ} : StdSimplex ℝ (Fin (k + 2)) :=
  StdSimplex.duple (s := 1 / 2) (t := 1 / 2) 0 1 (by norm_num) (by norm_num) (by norm_num)

/-- Row payoffs `(3, 0)`, `(0, 3)`, `(c, c)`. -/
def table (c : ℝ) : Fin 3 → Fin 2 → ℝ := ![![3, 0], ![0, 3], ![c, c]]

theorem mixedPayoff_half (c : ℝ) (y : Fin 2) : mixedPayoff (table c) half y = 3 / 2 := by
  fin_cases y <;>
    simp [mixedPayoff, half, table, Fin.sum_univ_three, Finsupp.single_apply] <;> norm_num

/-! ### Mixed but not pure domination (`c = 1`) -/

theorem mixed_dominates : IsStrictlyDominated (table 1) 2 half := by
  intro y
  rw [mixedPayoff_half]
  fin_cases y <;> simp [table] <;> norm_num

theorem no_pure_dominator : ¬ ∃ x : Fin 3, ∀ y, table 1 2 y < table 1 x y := by
  rintro ⟨x, hx⟩
  fin_cases x
  · have := hx 1; norm_num [table] at this
  · have := hx 0; norm_num [table] at this
  · have := hx 0; simp at this

/-- A pure dominator is exactly a point-mass mixture, so no point mass dominates. -/
theorem no_single_dominator (x : Fin 3) : ¬ IsStrictlyDominated (table 1) 2 (StdSimplex.single x) :=
  fun h => no_pure_dominator ⟨x, fun y => by simpa using h y⟩

theorem never_best_response : ¬ ∃ μ, IsBestResponse (table 1) μ 2 := by
  rw [exists_isBestResponse_iff_not_exists_isStrictlyDominated, not_not]
  exact ⟨half, mixed_dominates⟩

/-- The sign alternative on the difference table of row `2` takes its first branch. -/
example : ¬ ∃ p : StdSimplex ℝ (Fin 2),
    ∀ x, ∑ y, p.weights y * (table 1 x y - table 1 2 y) ≤ 0 := by
  rintro ⟨p, hp⟩
  have hdom := mixed_dominates
  have hbest : IsBestResponse (table 1) p 2 := fun x => by
    have := hp x
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    simp only [expectedPayoff]
    linarith
  exact hbest.not_isStrictlyDominated half hdom

/-! ### Tie boundary (`c = 3/2`) -/

theorem tie_best_response : IsBestResponse (table (3 / 2)) half 2 := by
  intro x
  fin_cases x <;>
    simp [expectedPayoff, half, table, Finsupp.single_apply] <;> norm_num

theorem tie_not_dominated : ¬ ∃ q, IsStrictlyDominated (table (3 / 2)) 2 q :=
  (exists_isBestResponse_iff_not_exists_isStrictlyDominated _ _).1 ⟨half, tie_best_response⟩

theorem tie_half_not_strict : ¬ IsStrictlyDominated (table (3 / 2)) 2 half := by
  intro h
  have := h 0
  rw [mixedPayoff_half] at this
  simp [table] at this

/-! ### Boundary: no states -/

example (A : Fin 1 → Empty → ℝ) : ¬ ∃ μ, IsBestResponse A μ 0 :=
  fun ⟨μ, _⟩ => by have := μ.nonempty; exact isEmptyElim (Classical.choice this)

example (A : Fin 1 → Empty → ℝ) : ∃ q, IsStrictlyDominated A 0 q :=
  ⟨StdSimplex.single 0, fun y => isEmptyElim y⟩

/-! ### Zero value: a single tied entry takes the belief branch -/

example : ¬ ∃ q : StdSimplex ℝ (Fin 1), ∀ _ : Fin 1, 0 < ∑ x, q.weights x * (0 : ℝ) := by
  simp

example : ∃ p : StdSimplex ℝ (Fin 1), ∀ _ : Fin 1, ∑ y, p.weights y * (0 : ℝ) ≤ 0 :=
  (exists_forall_pos_or_exists_forall_nonpos (fun _ _ : Fin 1 => (0 : ℝ))).resolve_left
    (by simp)

/-! ### Strategic-game bridge -/

/-- Row payoffs against three columns; the third column rewards row `2`. -/
def rowPayoff : Fin 3 → Fin 3 → ℝ := ![![3, 0, 0], ![0, 3, 0], ![1, 1, 10]]

/-- Player `0` gets `rowPayoff`; player `1` gets zero. -/
def game : StrategicGame (Fin 2) (fun _ => Fin 3) where
  payoff i σ := if i = 0 then rowPayoff (σ 0) (σ 1) else 0
  strategy_nonempty _ := ⟨0⟩

/-- Column restricted to its first two actions. -/
def colRestr : ∀ _ : Fin 2, Set (Fin 3) := fun _ => {0, 1}

example : Fintype (StrategicGame.OpponentProfile (fun _ : Fin 2 => Fin 3) 0) := inferInstance

/-- The opponent profile in which the column plays `c`. -/
def col (c : Fin 3) : StrategicGame.OpponentProfile (fun _ : Fin 2 => Fin 3) 0 := fun _ => c

theorem game_payoff_piSplitAt_symm (c b : Fin 3) :
    game.payoff 0 ((Equiv.piSplitAt 0 (fun _ : Fin 2 => Fin 3)).symm (b, col c)) =
      rowPayoff b c := by
  simp [game, col]

/-- Unrestricted, row `2` is a best response to the third column. -/
theorem row2_best_response_unrestricted :
    game.IsBestResponseToBelief 0 (StdSimplex.single (col 2)) Set.univ 2 := by
  intro b _
  simp only [StrategicGame.beliefPayoff_single, game_payoff_piSplitAt_symm]
  fin_cases b <;> simp [rowPayoff]

theorem row2_not_dominated_unrestricted :
    ¬ ∃ q, game.IsStrictlyDominatedByMixed 0 2 q :=
  (game.exists_isBestResponseToBelief_univ_iff_not_exists_isStrictlyDominatedByMixed 0 2).1
    ⟨_, row2_best_response_unrestricted⟩

/-- With the column restricted to `{0, 1}`, the half-half mixture dominates row `2`. -/
theorem row2_dominated_restricted : game.IsStrictlyDominatedByMixed 0 2 half colRestr := by
  intro σ hσ
  have h1 : σ 1 ∈ colRestr 1 := hσ 1 (by decide)
  simp only [colRestr, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  rcases h1 with h | h <;>
    simp [game, half, rowPayoff, Fin.sum_univ_three, Finsupp.single_apply, h] <;> norm_num

theorem row2_never_best_response_restricted :
    ¬ ∃ μ, StrategicGame.IsBeliefWithin μ colRestr ∧
      game.IsBestResponseToBelief 0 μ Set.univ 2 := by
  rw [game.exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed 0 Set.univ
    colRestr (Set.mem_univ _), not_not]
  exact ⟨half, fun _ _ => Set.mem_univ _, row2_dominated_restricted⟩

/-- Once row `0` is deleted, row `2` is a best response among `{1, 2}` to the first column. -/
theorem row2_best_response_survivors :
    game.IsBestResponseToBelief 0 (StdSimplex.single (col 0)) {1, 2} 2 := by
  intro b hb
  simp only [StrategicGame.beliefPayoff_single, game_payoff_piSplitAt_symm]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with rfl | rfl <;> simp [rowPayoff]

/-- The support restriction matters: half-half dominates row `2` against the restricted column,
but no mixture supported on the survivors `{1, 2}` does. -/
theorem row2_not_dominated_within_survivors :
    ¬ ∃ q : StdSimplex ℝ (Fin 3), (∀ b, q.weights b ≠ 0 → b ∈ ({1, 2} : Set (Fin 3))) ∧
      game.IsStrictlyDominatedByMixed 0 2 q colRestr :=
  (game.exists_isBestResponseToBelief_iff_not_exists_isStrictlyDominatedByMixed 0 {1, 2} colRestr
    (by simp)).1
    ⟨_, fun τ hτ j => by
      have hτ' : τ = col 0 := by
        by_contra hne
        exact hτ (by simp [StdSimplex.weights_single, Ne.symm hne])
      subst hτ'
      simp [col, colRestr], row2_best_response_survivors⟩

/-! ### Point-mass bridge to pure best responses -/

/-- The pure profile in which the row plays `r` and the column plays `c`. -/
def pureProfile (r c : Fin 3) : ∀ _ : Fin 2, Fin 3 := ![r, c]

theorem opponents_pureProfile (r c : Fin 3) :
    (Equiv.piSplitAt 0 (fun _ : Fin 2 => Fin 3) (pureProfile r c)).2 = col c := by
  funext j
  obtain ⟨j, hj⟩ := j
  fin_cases j
  · exact absurd rfl hj
  · rfl

/-- Against the third column, row `2` is a pure best response. -/
theorem row2_isBestResponse_col2 : game.IsBestResponse 0 (pureProfile 0 2) 2 := by
  rw [← StrategicGame.isBestResponseToBelief_single_iff, opponents_pureProfile]
  exact row2_best_response_unrestricted

/-- Against the first column, row `2` is not a pure best response: row `0` earns `3 > 1`. -/
theorem row2_not_isBestResponse_col0 : ¬ game.IsBestResponse 0 (pureProfile 2 0) 2 := by
  rw [← StrategicGame.isBestResponseToBelief_single_iff, opponents_pureProfile]
  intro h
  have := h 0 (Set.mem_univ _)
  simp only [StrategicGame.beliefPayoff_single, game_payoff_piSplitAt_symm] at this
  norm_num [rowPayoff] at this

/-- The reassembly lemma, read off on a concrete profile. -/
example : Function.update (pureProfile 2 1) 0 0 =
    (Equiv.piSplitAt 0 (fun _ : Fin 2 => Fin 3)).symm (0, col 1) := by
  rw [StrategicGame.update_eq_piSplitAt_symm, opponents_pureProfile]

/-! ### Table bridge to `LemkeHowsonWanted.bestResponses₁` -/

/-- At the tie, row `2` is a pure best response of the bimatrix row player to the uniform
column mixture. -/
theorem tie_mem_bestResponses₁ :
    (2 : Fin 3) ∈ LemkeHowsonWanted.bestResponses₁ (table (3 / 2)) half := by
  rw [mem_bestResponses₁_iff_isBestResponse]
  exact tie_best_response

/-- For `c = 1`, row `2` is a pure best response to no column mixture. -/
theorem not_mem_bestResponses₁ (μ : StdSimplex ℝ (Fin 2)) :
    (2 : Fin 3) ∉ LemkeHowsonWanted.bestResponses₁ (table 1) μ :=
  (forall_not_mem_bestResponses₁_iff _ _).2 ⟨half, mixed_dominates⟩ μ

/-- Against the first column, row `0` is a pure best response. -/
example : (0 : Fin 3) ∈ LemkeHowsonWanted.bestResponses₁ (table 1) (StdSimplex.single 0) := by
  rw [mem_bestResponses₁_iff_isBestResponse]
  intro x
  fin_cases x <;> simp [table]

end BestReplyAlternativeTest
