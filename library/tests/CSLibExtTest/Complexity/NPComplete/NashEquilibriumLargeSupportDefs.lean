/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NashEquilibriumLargeSupportDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.NashEquilibriumLargeSupport

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Convexity MathlibExt.GameTheory.MixedNashExistence
open Convexity MathlibExt.GameTheory.MixedNashExistence

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NashEquilibriumLargeSupportInstance) :
    nashEquilibriumLargeSupportDec (bitEncode i) = true ↔
      WellFormed i ∧ NashEquilibriumLargeSupportFeasible i := by
  simp [nashEquilibriumLargeSupportDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := NashEquilibriumLargeSupportInstance

/-- A payoff that is the same at every pure profile is also the expected payoff. -/
private theorem expectedPayoff_const {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, StdSimplex ℝ (A i)) (p : ι)
    (c : ℝ) (h : ∀ a, u p a = c) : expectedPayoff u σ p = c := by
  unfold expectedPayoff
  simp_rw [h, ← Finset.sum_mul]
  rw [← Fintype.prod_sum]
  simp [StdSimplex.total_of_fintype]

/-- The `1 × 1` game with payoff `a` to player 1 and `b` to player 2, and last component `k`. -/
private abbrev game (a b : ℕ) (k : ℕ) : Inst := (1, 1, [[((a, 0), 1)]], [[((b, 0), 1)]], k)

/-- A pure strategy of a `1 × 1` game is the strategy `0`. -/
private theorem strategy_zero {a b : ℕ} {k : ℕ} (p : Fin 2) (x : Strategy (game a b k) p) :
    (x : ℕ) = 0 := by
  have h : (x : ℕ) < 1 := by
    have := x.2
    split at this <;> exact this
  omega

/-- Every pure profile of the `1 × 1` game pays `a` to player 1 and `b` to player 2. -/
private theorem utility_game (a b : ℕ) (k : ℕ) (q : ∀ p, Strategy (game a b k) p) :
    utility (game a b k) 0 q = a ∧ utility (game a b k) 1 q = b := by
  simp [utility, ratValue]

/-- Both players of the `1 × 1` game have a strategy. -/
private instance (a b : ℕ) (k : ℕ) (p : Fin 2) : Nonempty (Strategy (game a b k) p) :=
  ⟨⟨0, by simp⟩⟩


/-- A mixed strategy puts positive weight on some pure strategy. -/
private theorem support_pos {A : Fin 2 → Type} [∀ p, Fintype (A p)]
    (σ : ∀ p, StdSimplex ℝ (A p)) (p : Fin 2) : 1 ≤ (σ p).weights.support.card := by
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finsupp.support_eq_empty]
  intro h
  have := (σ p).total_of_fintype
  simp [h] at this


/-- `ratValue` reads `((a, b), q)` as `(a - b) / q`, and as `0` when `q = 0`. -/
example : ratValue ((1, 3), 2) = -1 ∧ ratValue ((5, 0), 0) = 0 := by
  constructor <;> norm_num [ratValue]

/-- The `1 × 1` game paying `1` and `2` is well formed. -/
private theorem game_wellFormed (k : ℕ) (hk : 1 ≤ k) :
    WellFormed (game 1 2 k) :=
  ⟨Nat.one_pos, Nat.one_pos, by unfold IsMatrix; dsimp only; decide,
    by unfold IsMatrix; dsimp only; decide, hk⟩

/-- Every equilibrium of the `1 × 1` game has supports of size `1`: accepted with `k = 1`. -/
example : nashEquilibriumLargeSupportDec (bitEncode (game 1 2 1)) = true := by
  obtain ⟨σ, hσ⟩ := exists_isMixedNash (utility (game 1 2 1))
  refine (dec_bitEncode _).2 ⟨game_wellFormed _ (by decide), σ, hσ, ?_⟩
  exact fun p => support_pos σ p

/-- A player with one pure strategy has a support of size at most `1 < 2`. -/
private theorem game_infeasible :
    ¬ NashEquilibriumLargeSupportFeasible (game 1 2 2) := by
  rintro ⟨σ, -, h⟩
  have := (h 0).trans (Finset.card_le_univ _)
  simp at this

/-- The decision problem rejects the well-formed `1 × 1` game with the larger bound. -/
example : WellFormed (game 1 2 2) ∧
    nashEquilibriumLargeSupportDec (bitEncode (game 1 2 2)) = false := by
  refine ⟨game_wellFormed _ (by decide), ?_⟩
  cases h : nashEquilibriumLargeSupportDec (bitEncode (game 1 2 2))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 game_infeasible

/-- The bound must be at least `1`, although `k = 0` is met by every equilibrium. -/
example : NashEquilibriumLargeSupportFeasible (game 1 2 0) ∧ ¬ WellFormed (game 1 2 0) := by
  obtain ⟨σ, hσ⟩ := exists_isMixedNash (utility (game 1 2 0))
  exact ⟨⟨σ, hσ, fun _ => Nat.zero_le _⟩, fun h => absurd h.2.2.2.2 (by decide)⟩

/-- A payoff matrix with too many columns is malformed. -/
example :
    ¬ WellFormed ((1, 1, [[((1, 0), 1), ((1, 0), 1)]], [[((2, 0), 1)]], 1) : Inst) :=
  fun h => absurd h.2.2.1 (by unfold IsMatrix; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : nashEquilibriumLargeSupportDec [true] = false := by
  have h : bitDecode (α := NashEquilibriumLargeSupportInstance) [true] = none := rfl
  simp [nashEquilibriumLargeSupportDec, h]

end MetaMathlibExt.Complexity.NPComplete.NashEquilibriumLargeSupport
