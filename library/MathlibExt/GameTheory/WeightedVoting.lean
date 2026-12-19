/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SimpleGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Weighted voting games

A weighted voting game `[q; w₁, …, wₙ]` gives each player a nonnegative integer weight `wᵢ`; a
coalition wins, and is worth `1`, when its total weight reaches the quota `q`, and is worth `0`
otherwise. A positive quota makes the empty coalition lose, so the game is a normalized TU game
(`weightedGame`). It is always `0`/`1`-valued and monotone, and it is simple in the sense of
Osborne and Rubinstein exactly when the quota is at most the total weight
(`isSimple_weightedGame_iff`).

In such a game player `i` is pivotal for the coalition `S` of its predecessors exactly when
`w(S) < q ≤ w(S) + wᵢ` (`isPivotal_weightedGame_coe_iff_of_notMem`). The Shapley value of `i`,
its Shapley–Shubik power, is therefore the number of orders satisfying this inequality divided by
`n!` (`shapleyFormula_weightedGame`), and it is positive exactly when one order does
(`shapleyFormula_weightedGame_pos_iff`), or equivalently when some coalition `S` without `i` has
`w(S) < q ≤ w(S) + wᵢ` (`shapleyFormula_weightedGame_pos_iff_exists_coalition`). A player of
weight zero is a null player with power `0`, and a player has a veto exactly when the others
together fall short of the quota (`isVeto_weightedGame_iff`).

## References

* L. S. Shapley and M. Shubik, "A Method for Evaluating the Distribution of Power in a Committee
  System", *American Political Science Review* 48 (1954), 787–792.
* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Exercise 261.1 and Definition 291.2.
* Yasuko Matsui and Tomomi Matsui, "NP-completeness for calculating power indices of weighted
  majority games", *Theoretical Computer Science* 263 (2001), 305–310, problem SS1.
-/

namespace MathlibExt.GameTheory.WeightedVoting

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.SimpleGame

variable {Player : Type*} [Fintype Player]

/-- **Weighted voting game** `[q; w]`. Given nonnegative integer weights `w` and a positive quota
`q > 0`, a coalition is worth `1` if its total weight is at least `q` and `0` otherwise. -/
noncomputable def weightedGame (w : Player → ℕ) (q : ℕ) (hq : 0 < q) : CoopGame Player where
  charFun S := by
    classical
    exact if q ≤ ∑ i ∈ univ.filter (· ∈ S), w i then 1 else 0
  empty := by
    split_ifs with h
    · simp only [Set.mem_empty_iff_false, filter_false, sum_empty] at h
      omega
    · rfl

variable {w : Player → ℕ} {q : ℕ} {hq : 0 < q}

/-- **Worth of a finite coalition in a weighted voting game.** A finite coalition `T` is worth `1`
when `q ≤ ∑ i ∈ T, w i` and `0` otherwise. -/
theorem weightedGame_charFun_coe (T : Finset Player) :
    (weightedGame w q hq).charFun ↑T = if q ≤ ∑ i ∈ T, w i then 1 else 0 := by
  classical
  have h : univ.filter (· ∈ (T : Set Player)) = T := by
    ext i
    simp
  simp only [weightedGame]
  congr 2
  convert congrArg (fun s => ∑ i ∈ s, w i) h

/-- **Worth of the grand coalition in a weighted voting game.** The grand coalition is worth `1`
when `q ≤ ∑ i, w i` and `0` otherwise. -/
theorem weightedGame_charFun_univ :
    (weightedGame w q hq).charFun Set.univ = if q ≤ ∑ i, w i then 1 else 0 := by
  rw [← coe_univ, weightedGame_charFun_coe]

/-- **Winning coalitions in a weighted voting game.** A finite coalition `T` wins in `[q; w]`
exactly when `q ≤ ∑ i ∈ T, w i`. -/
theorem isWinning_weightedGame_coe_iff (T : Finset Player) :
    IsWinning (weightedGame w q hq) ↑T ↔ q ≤ ∑ i ∈ T, w i := by
  rw [IsWinning, weightedGame_charFun_coe]
  split_ifs with h <;> simp [h]

/-- **Weighted voting games are zero-one games.** Every coalition in `[q; w]` is worth `0` or
`1`. -/
theorem isZeroOne_weightedGame : IsZeroOne (weightedGame w q hq) := by
  intro S
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  rw [weightedGame_charFun_coe]
  split_ifs <;> simp

/-- **Weighted voting games are monotone.** If `S ⊆ S'`, then the worth of `S` in `[q; w]` is at
most the worth of `S'`. -/
theorem monotone_weightedGame : Monotone (weightedGame w q hq).charFun := by
  intro S S' hSS'
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  obtain ⟨T', rfl⟩ := S'.toFinite.exists_finset_coe
  rw [weightedGame_charFun_coe, weightedGame_charFun_coe]
  have hle : ∑ i ∈ T, w i ≤ ∑ i ∈ T', w i := sum_le_sum_of_subset (coe_subset.mp hSS')
  split_ifs with h h' <;> norm_num
  omega

/-- **Marginal contributions in a weighted voting game are `0` or `1`.** The marginal
contribution of `i` to `S` is `1` when `i` is pivotal for `S` and `0` otherwise. -/
theorem marginal_weightedGame (S : Set Player) (i : Player)
    [Decidable (IsPivotal (weightedGame w q hq) S i)] :
    (weightedGame w q hq).charFun (insert i S) - (weightedGame w q hq).charFun S =
      if IsPivotal (weightedGame w q hq) S i then 1 else 0 :=
  marginal_eq_ite isZeroOne_weightedGame monotone_weightedGame S i

/-- **A weighted voting game is simple exactly when the quota is at most the total weight.** -/
theorem isSimple_weightedGame_iff : IsSimple (weightedGame w q hq) ↔ q ≤ ∑ i, w i := by
  constructor
  · intro h
    have := h.grand
    rw [weightedGame_charFun_univ] at this
    by_contra hlt
    simp [hlt] at this
  · intro h
    exact ⟨isZeroOne_weightedGame, by simp [weightedGame_charFun_univ, h]⟩

variable [DecidableEq Player]

/-- **Pivots in a weighted voting game.** Player `i` is pivotal for `T` exactly when `T` falls
short of the quota and `T ∪ {i}` reaches it. -/
theorem isPivotal_weightedGame_coe_iff (T : Finset Player) (i : Player) :
    IsPivotal (weightedGame w q hq) ↑T i ↔
      ∑ j ∈ T, w j < q ∧ q ≤ ∑ j ∈ insert i T, w j := by
  rw [IsPivotal, ← coe_insert, weightedGame_charFun_coe, weightedGame_charFun_coe]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      simp [not_lt.mp h] at h0
    · by_contra h
      simp [h] at h1
  · rintro ⟨h0, h1⟩
    simp [not_le.mpr h0, h1]

omit [DecidableEq Player] in
/-- **Pivots in a weighted voting game, for a coalition without the player.** For `i ∉ T`, player
`i` is pivotal for `T` exactly when `w(T) < q ≤ w(T) + wᵢ`. -/
theorem isPivotal_weightedGame_coe_iff_of_notMem {T : Finset Player} {i : Player} (hi : i ∉ T) :
    IsPivotal (weightedGame w q hq) ↑T i ↔ ∑ j ∈ T, w j < q ∧ q ≤ ∑ j ∈ T, w j + w i := by
  classical
  rw [isPivotal_weightedGame_coe_iff, sum_insert hi, add_comm (w i)]

/-- **Shapley–Shubik power in a weighted voting game** (Shapley and Shubik 1954). The Shapley
value of player `i` is the number of orders in which the predecessors `P` of `i` satisfy
`w(P) < q ≤ w(P) + wᵢ`, divided by `n!`. -/
theorem shapleyFormula_weightedGame (i : Player) :
    shapleyFormula (weightedGame w q hq) i =
      ((univ.filter fun e : Fin (Fintype.card Player) ≃ Player =>
          ∑ j ∈ predecessors e i, w j < q ∧ q ≤ ∑ j ∈ predecessors e i, w j + w i).card : ℝ) /
        (Fintype.card Player).factorial := by
  rw [shapleyFormula_eq_card_pivotalOrders_div isZeroOne_weightedGame monotone_weightedGame,
    pivotalOrders]
  congr 3
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self e i)

/-- **Positive power exactly at a pivot.** In a weighted voting game, the Shapley value of player
`i` is positive exactly when some order has predecessors `P` of `i` with
`w(P) < q ≤ w(P) + wᵢ`. -/
theorem shapleyFormula_weightedGame_pos_iff (i : Player) :
    0 < shapleyFormula (weightedGame w q hq) i ↔
      ∃ e : Fin (Fintype.card Player) ≃ Player,
        ∑ j ∈ predecessors e i, w j < q ∧ q ≤ ∑ j ∈ predecessors e i, w j + w i := by
  rw [shapleyFormula_pos_iff isZeroOne_weightedGame monotone_weightedGame]
  exact exists_congr fun e =>
    isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self e i)

/-- **Positive power from a coalition witness** (the form of the Shapley–Shubik positive-power
question in Matsui and Matsui 2001, problem SS1). In a weighted voting game, the Shapley value of
player `i` is positive exactly when some coalition `S` without `i` has
`w(S) < q ≤ w(S) + wᵢ`. -/
theorem shapleyFormula_weightedGame_pos_iff_exists_coalition (i : Player) :
    0 < shapleyFormula (weightedGame w q hq) i ↔
      ∃ S : Finset Player, i ∉ S ∧ ∑ j ∈ S, w j < q ∧ q ≤ ∑ j ∈ S, w j + w i := by
  rw [shapleyFormula_pos_iff_exists_coalition isZeroOne_weightedGame monotone_weightedGame]
  exact exists_congr fun S => and_congr_right fun hi =>
    isPivotal_weightedGame_coe_iff_of_notMem hi

omit [DecidableEq Player] in
/-- **A weightless player is a null player.** If `w i = 0`, then `i` is a null player in
`[q; w]`. -/
theorem isNullPlayer_weightedGame {i : Player} (hi : w i = 0) :
    IsNullPlayer (weightedGame w q hq) i := by
  classical
  intro S _
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  rw [← coe_insert, weightedGame_charFun_coe, weightedGame_charFun_coe,
    sum_insert_of_eq_zero_if_notMem fun _ => hi]

/-- **A weightless player has no power.** If `w i = 0`, then the Shapley value of `i` in `[q; w]`
is `0`. -/
theorem shapleyFormula_weightedGame_eq_zero {i : Player} (hi : w i = 0) :
    shapleyFormula (weightedGame w q hq) i = 0 :=
  shapleyFormula_satisfiesNullPlayerAxiom _ _ (isNullPlayer_weightedGame hi)

/-- **Veto players in a weighted voting game.** Player `i` has a veto exactly when the total
weight of the other players is below the quota. -/
theorem isVeto_weightedGame_iff (i : Player) :
    IsVeto (weightedGame w q hq) i ↔ ∑ j ∈ univ.erase i, w j < q := by
  constructor
  · intro h
    by_contra hle
    have hw : IsWinning (weightedGame w q hq) ↑(univ.erase i) :=
      (isWinning_weightedGame_coe_iff _).2 (not_lt.mp hle)
    simpa using h _ hw
  · intro hlt S hS
    obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
    rw [isWinning_weightedGame_coe_iff] at hS
    by_contra hi
    have hsub : T ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨fun h => hi (h ▸ hj), mem_univ j⟩
    have := sum_le_sum_of_subset (f := w) hsub
    omega

end MathlibExt.GameTheory.WeightedVoting
