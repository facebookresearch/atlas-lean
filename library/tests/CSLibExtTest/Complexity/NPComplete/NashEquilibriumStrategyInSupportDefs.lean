/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NashEquilibriumStrategyInSupportDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.NashEquilibriumStrategyInSupport

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Convexity MathlibExt.GameTheory.MixedNashExistence

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NashEquilibriumStrategyInSupportInstance) :
    nashEquilibriumStrategyInSupportDec (bitEncode i) = true ↔ WellFormed i ∧ NashEquilibriumStrategyInSupportFeasible i := by
  simp [nashEquilibriumStrategyInSupportDec, bitDecode_bitEncode]

/-- The `1 × 1` game whose one payoff is `(0 - 0) / q` for both players, with `s = 0`. -/
private abbrev zeroGame (q : ℕ) : NashEquilibriumStrategyInSupportInstance :=
  (1, 1, [[((0, 0), q)]], [[((0, 0), q)]], 0)

/-- Every payoff of `zeroGame q` is `0`. -/
private theorem utility_zero (q : ℕ) (p : Fin 2) (a : ∀ r, Strategy (zeroGame q) r) :
    utility (zeroGame q) p a = 0 := by
  have h0 : ((a 0 : ℕ)) = 0 := by have := (a 0).isLt; change _ < 1 at this; omega
  have h1 : ((a 1 : ℕ)) = 0 := by have := (a 1).isLt; change _ < 1 at this; omega
  unfold utility
  rw [h0, h1]
  fin_cases p <;> simp [ratValue]

/-- The pure strategy `0` of a player of `zeroGame q`. -/
private def zeroStrategy (q : ℕ) (p : Fin 2) : Strategy (zeroGame q) p :=
  ⟨0, by fin_cases p <;> simp⟩

/-- In `zeroGame q` every profile is a Nash equilibrium, and the point mass on strategy `0`
puts strategy `s = 0` of player 1 in the support. -/
private theorem zeroGame_feasible (q : ℕ) :
    NashEquilibriumStrategyInSupportFeasible (zeroGame q) := by
  refine ⟨fun p => StdSimplex.single (zeroStrategy q p), fun i τ => ?_,
    zeroStrategy q 0, rfl, by simp⟩
  simp [expectedPayoff, utility_zero]

/-- The decision problem accepts the `1 × 1` game with payoff `0`, for strategy `0`. -/
example : nashEquilibriumStrategyInSupportDec (bitEncode (zeroGame 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed IsMatrix; decide, zeroGame_feasible 1⟩

/-- A `2 × 1` game in which strategy `0` of player 1 pays `1` and strategy `1` pays `0`; the
question asks for strategy `1`. -/
private abbrev dom : NashEquilibriumStrategyInSupportInstance :=
  (2, 1, [[((1, 0), 1)], [((0, 0), 1)]], [[((0, 0), 1)], [((0, 0), 1)]], 1)

/-- Strategy `0` of player 1 in `dom`. -/
private def x0 : Strategy dom 0 := ⟨0, by show 0 < 2; decide⟩

/-- Strategy `1` of player 1 in `dom`. -/
private def x1 : Strategy dom 0 := ⟨1, by show 1 < 2; decide⟩

/-- The one strategy of player 2 in `dom`. -/
private def y0 : Strategy dom 1 := ⟨0, by show 0 < 1; decide⟩

/-- Player 1's payoff in `dom` is `1` for strategy `0` and `0` for strategy `1`. -/
private theorem dom_utility (a : ∀ r, Strategy dom r) :
    utility dom 0 a = if (a 0 : ℕ) = 0 then 1 else 0 := by
  have h1 : ((a 1 : ℕ)) = 0 := by have := (a 1).isLt; change _ < 1 at this; omega
  have h0 : ((a 0 : ℕ)) < 2 := (a 0).isLt
  unfold utility
  rw [h1]
  obtain h | h : (a 0 : ℕ) = 0 ∨ (a 0 : ℕ) = 1 := by omega
  · rw [h]
    simp [ratValue]
  · rw [h]
    simp [ratValue]

/-- Player 1's expected payoff in `dom` is the weight of strategy `0` times the weight of player
2's one strategy. -/
private theorem dom_payoff (σ : ∀ p, StdSimplex ℝ (Strategy dom p)) :
    expectedPayoff (utility dom) σ 0 = (σ 0).weights x0 * (σ 1).weights y0 := by
  unfold expectedPayoff
  rw [← (piFinTwoEquiv (Strategy dom)).symm.sum_comp, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x0 fun x hx => ?_]
  · rw [Fintype.sum_eq_single y0 fun y hy => absurd (Fin.ext (by
      have := y.isLt; change _ < 1 at this; simp [y0])) hy]
    simp [Fin.prod_univ_two, dom_utility, x0]
  · refine Finset.sum_eq_zero fun y _ => ?_
    have : (x : ℕ) ≠ 0 := fun h => hx (Fin.ext (by simp [x0, h]))
    simp [Fin.prod_univ_two, dom_utility, this]

/-- The weights of a mixed strategy sum to `1`. -/
private theorem sum_weights {X : Type} [Fintype X] (w : StdSimplex ℝ X) :
    ∑ x, w.weights x = 1 := by
  rw [← w.total, Finsupp.sum_fintype _ _ (fun _ => rfl)]

/-- In `dom` strategy `0` strictly dominates strategy `1`, so no equilibrium plays `1`: moving
its weight to strategy `0` would raise player 1's payoff. -/
private theorem dom_not_feasible : ¬ NashEquilibriumStrategyInSupportFeasible dom := by
  rintro ⟨σ, hnash, x, hx, hpos⟩
  have hx1 : x = x1 := Fin.ext (by simpa [x1] using hx)
  subst hx1
  have h1 : (σ 1).weights y0 = 1 := by
    rw [← sum_weights (σ 1), Fintype.sum_eq_single y0 fun y hy => absurd (Fin.ext (by
      have := y.isLt; change _ < 1 at this; simp [y0])) hy]
  have h0 : (σ 0).weights x0 + (σ 0).weights x1 = 1 := by
    rw [← sum_weights (σ 0), Fintype.sum_eq_add x0 x1 (by decide) fun z hz => absurd (Fin.ext (by
      have := z.isLt; change _ < 2 at this
      have h0 := hz.1; have h1 := hz.2
      simp only [x0, x1, ne_eq, Fin.ext_iff] at h0 h1
      omega)) hz.1]
  have hdev := hnash 0 (StdSimplex.single x0)
  rw [dom_payoff, dom_payoff, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), h1,
    StdSimplex.weights_single, Finsupp.single_eq_same] at hdev
  linarith

/-- It rejects `dom`, a well-formed game whose dominated strategy `1` is in no equilibrium's
support. -/
example : WellFormed dom ∧ nashEquilibriumStrategyInSupportDec (bitEncode dom) = false :=
  ⟨by unfold WellFormed IsMatrix; decide, by
    simp [nashEquilibriumStrategyInSupportDec, bitDecode_bitEncode, dom_not_feasible]⟩

/-- It rejects a strategy `s = 1` that player 1 does not have: no strategy has index `1`, so the
instance is infeasible, and well formedness rejects it too. -/
example : nashEquilibriumStrategyInSupportDec
    (bitEncode ((1, 1, [[((0, 0), 1)]], [[((0, 0), 1)]], 1) :
      NashEquilibriumStrategyInSupportInstance)) = false := by
  have hinf : ¬ NashEquilibriumStrategyInSupportFeasible
      ((1, 1, [[((0, 0), 1)]], [[((0, 0), 1)]], 1) : NashEquilibriumStrategyInSupportInstance) := by
    rintro ⟨σ, -, x, hx, -⟩
    have := x.isLt
    change _ < 1 at this
    change (x : ℕ) = 1 at hx
    omega
  simp [nashEquilibriumStrategyInSupportDec, bitDecode_bitEncode, hinf]

/-- It rejects the denominator `0`: the payoff reads as `0`, the game is still solved by any
profile, and only the requirement of positive denominators rejects it. -/
example : NashEquilibriumStrategyInSupportFeasible (zeroGame 0) ∧
    nashEquilibriumStrategyInSupportDec (bitEncode (zeroGame 0)) = false := by
  have hw : ¬ WellFormed (zeroGame 0) := by unfold WellFormed IsMatrix; decide
  exact ⟨zeroGame_feasible 0, by simp [nashEquilibriumStrategyInSupportDec, bitDecode_bitEncode,
    hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : nashEquilibriumStrategyInSupportDec [true] = false := by
  have h : bitDecode (α := NashEquilibriumStrategyInSupportInstance) [true] = none := rfl
  simp [nashEquilibriumStrategyInSupportDec, h]

end MetaMathlibExt.Complexity.NPComplete.NashEquilibriumStrategyInSupport
