/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PolymatrixGame

/-! # Tests for polymatrix games

A three-player game in which each player pays one unit for every other player whose choice
differs from its own: its costs at one profile, its symmetry, its strategic-game payoffs and a
pure Nash equilibrium of that strategic game. A two-player game in which only one player pays is
not symmetric. In two-player games, the correspondence with pairs of payoff matrices is checked
in both directions, symmetry is equality of the two payoff matrices, and the bimatrix criterion
shows that every mixed profile of a game with zero costs is a mixed Nash equilibrium.
-/

namespace MathlibExtTest.GameTheory.PolymatrixGame

open Convexity MathlibExt.GameTheory MathlibExt.GameTheory.PolymatrixGame
open MathlibExt.GameTheory.MixedNashExistence (IsMixedNash)
open MathlibExt.GameTheory.LemkeHowsonWanted (bilinPayoff IsBimatrixNash)

/-- Three players choose a bit; each pays one unit to every other player whose bit differs. -/
private def mismatch : PolymatrixGame (Fin 3) fun _ => Bool where
  costMatrix _ _ _ a b := if a = b then 0 else 1

/-- Player `0` disagrees with both other players at `(true, false, false)`. -/
example : mismatch.cost 0 ![true, false, false] = 2 := by
  rw [cost_eq_sum_dite]
  norm_num [mismatch, Fin.sum_univ_three]

/-- Player `1` disagrees only with player `0` there. -/
example : mismatch.cost 1 ![true, false, false] = 1 := by
  rw [cost_eq_sum_dite]
  norm_num [mismatch, Fin.sum_univ_three]

example : mismatch.IsSymmetric := by
  intro i j h a b
  simp only [mismatch, eq_comm]

example : (mismatch.toStrategicGame fun _ => ⟨true⟩).payoff 0 ![true, false, false] = -2 := by
  rw [toStrategicGame_payoff, cost_eq_sum_dite]
  norm_num [mismatch, Fin.sum_univ_three]

/-- When everyone plays `true`, nobody pays, and no player can lower its nonnegative cost. -/
example : (mismatch.toStrategicGame fun _ => ⟨true⟩).IsNash fun _ => true := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  simp only [toStrategicGame_payoff, neg_le_neg_iff]
  have hzero : mismatch.cost i (fun _ => true) = 0 := by
    rw [cost_eq_sum_dite]
    exact Finset.sum_eq_zero fun j _ => by split <;> simp [mismatch]
  rw [hzero, cost_eq_sum_dite]
  exact Finset.sum_nonneg fun j _ => by
    split
    · exact le_rfl
    · simp only [mismatch]
      split <;> norm_num

/-- Two players; player `0` pays one unit when the bits agree, player `1` never pays. -/
private def oneSided : PolymatrixGame (Fin 2) fun _ => Bool where
  costMatrix i _ _ a b := if i = 0 ∧ a = b then 1 else 0

example : ¬ oneSided.IsSymmetric := by
  intro h
  have := h 0 1 (by decide) true true
  norm_num [oneSided] at this

/-- The two-player game of a pair of payoff matrices has that pair as its bimatrix game. -/
example (A B : Bool → Bool → ℝ) :
    bimatrixEquiv (bimatrixEquiv.symm (A, B) : PolymatrixGame (Fin 2) fun _ => Bool) = (A, B) :=
  Equiv.apply_symm_apply _ _

/-- The costs of that game are the negated payoffs. -/
example (A B : Bool → Bool → ℝ) (s : ∀ _ : Fin 2, Bool) :
    -(bimatrixEquiv.symm (A, B) : PolymatrixGame (Fin 2) fun _ => Bool).cost 0 s = A (s 0) (s 1) ∧
      -(bimatrixEquiv.symm (A, B) : PolymatrixGame (Fin 2) fun _ => Bool).cost 1 s =
        B (s 0) (s 1) := by
  simpa using neg_cost_fin_two (bimatrixEquiv.symm (A, B)) s

/-- The bimatrix game of `oneSided`: player `0` gets `-1` on agreement, player `1` gets `0`. -/
example : bimatrixEquiv oneSided = (fun a b => if a = b then -1 else 0, fun _ _ => 0) := by
  refine Prod.ext (funext₂ fun a b => ?_) (funext₂ fun a b => ?_) <;>
    by_cases h : a = b <;> simp [bimatrixEquiv, oneSided, h]

/-- A two-player polymatrix game is symmetric exactly when its two payoff matrices agree, that is
when its bimatrix game is a coordination game. -/
example {S : Fin 2 → Type*} (G : PolymatrixGame (Fin 2) S) :
    G.IsSymmetric ↔ (bimatrixEquiv G).1 = (bimatrixEquiv G).2 := by
  constructor
  · intro h
    funext a b
    simp only [bimatrixEquiv, Equiv.coe_fn_mk, neg_inj]
    exact h 0 1 (by decide) a b
  · intro h i j hij a b
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [bimatrixEquiv] using congrFun₂ h a b
    · simpa [bimatrixEquiv] using (congrFun₂ h b a).symm
    · exact absurd rfl hij

/-- A two-player game in which nobody ever pays. -/
private def zeroGame : PolymatrixGame (Fin 2) fun _ => Bool where
  costMatrix _ _ _ _ _ := 0

/-- Every mixed profile of the game with zero costs is a mixed Nash equilibrium. -/
example (σ : ∀ _ : Fin 2, StdSimplex ℝ Bool) :
    IsMixedNash (fun i s => -zeroGame.cost i s) σ := by
  rw [isMixedNash_iff_isBimatrixNash]
  have h : bimatrixEquiv zeroGame = (fun _ _ => 0, fun _ _ => 0) := by
    refine Prod.ext (funext₂ fun _ _ => ?_) (funext₂ fun _ _ => ?_) <;>
      simp [bimatrixEquiv, zeroGame]
  rw [h]
  simp [IsBimatrixNash, bilinPayoff]

/-- The general two-player criterion, for the payoffs of matching pennies: player `0` wins
when the bits agree, player `1` when they differ. -/
example (σ : ∀ _ : Fin 2, StdSimplex ℝ Bool) :
    IsMixedNash (fun i (s : ∀ _ : Fin 2, Bool) => if (s 0 = s 1) = (i = 0) then 1 else -1) σ ↔
      IsBimatrixNash (fun a b => if a = b then 1 else -1) (fun a b => if a = b then -1 else 1)
        (σ 0) (σ 1) := by
  rw [MixedNashExistence.isMixedNash_fin_two_iff_isBimatrixNash]
  refine Iff.of_eq ?_
  congr 1 <;> funext a b <;> by_cases h : a = b <;> simp [h]

end MathlibExtTest.GameTheory.PolymatrixGame
