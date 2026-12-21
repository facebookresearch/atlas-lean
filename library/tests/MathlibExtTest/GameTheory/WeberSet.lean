/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeberSet
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue

/-! ### Every payoff vector of the Weber set is efficient -/

-- The efficient payoff vectors form a convex set that contains every marginal vector.
private theorem weberSet_sum_eq {Player : Type*} [Fintype Player] [DecidableEq Player]
    (v : CoopGame Player) {x : Player → ℝ} (hx : x ∈ weberSet v) :
    ∑ i, x i = v.charFun Set.univ :=
  (isLeast_weberSet v).2
    ⟨convex_hyperplane ⟨fun _ _ => sum_add_distrib, fun _ _ => (mul_sum _ _ _).symm⟩ _,
      fun e => sum_marginalVector v e⟩ hx

/-! ### No players: the Weber set is the whole one-point space -/

example (v : CoopGame (Fin 0)) : weberSet v = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : x = marginalVector v (finCongr (Fintype.card_fin 0)) := Subsingleton.elim _ _
  exact hx ▸ (isLeast_weberSet v).1.2 _

/-! ### Two players who need each other: marginal vectors `(0, 1)` and `(1, 0)` -/

private def weberOrd01 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)

private def weberOrd10 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := weberOrd01.trans (Equiv.swap 0 1)

-- In the unanimity game of both players, the player arriving second adds the whole worth `1`.
private theorem weberMarginal01 :
    marginalVector (unanimity (univ : Finset (Fin 2))) weberOrd01 = ![0, 1] := by
  have h0 : predecessors weberOrd01 0 = ∅ := by decide
  have h1 : predecessors weberOrd01 1 = {0} := by decide
  have hu : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have h10 : ({1, 0} : Set (Fin 2)) = Set.univ := by ext j; fin_cases j <;> simp
  funext i
  fin_cases i <;> simp [marginalVector, h0, h1, unanimity_charFun hu, h10]

private theorem weberMarginal10 :
    marginalVector (unanimity (univ : Finset (Fin 2))) weberOrd10 = ![1, 0] := by
  have h0 : predecessors weberOrd10 0 = {1} := by decide
  have h1 : predecessors weberOrd10 1 = ∅ := by decide
  have hu : (univ : Finset (Fin 2)) ≠ ∅ := by decide
  have h01 : ({0, 1} : Set (Fin 2)) = Set.univ := by ext j; fin_cases j <;> simp
  funext i
  fin_cases i <;> simp [marginalVector, h0, h1, unanimity_charFun hu, h01]

-- The equal split is the midpoint of the two marginal vectors, with weight `1/2` on each order.
example : ![1 / 2, 1 / 2] ∈ weberSet (unanimity (univ : Finset (Fin 2))) := by
  have hne : weberOrd01 ≠ weberOrd10 := by decide
  let w : (Fin (Fintype.card (Fin 2)) ≃ Fin 2) → ℝ := fun e =>
    if e = weberOrd01 ∨ e = weberOrd10 then 1 / 2 else 0
  refine (mem_weberSet_iff _ _).2 ⟨w, fun e => ?_, ?_, ?_⟩
  · simp only [w]
    split_ifs <;> norm_num
  · rw [Fintype.sum_eq_add weberOrd01 weberOrd10 hne fun e he => by simp [w, he.1, he.2]]
    norm_num [w, hne, hne.symm]
  · rw [Fintype.sum_eq_add weberOrd01 weberOrd10 hne fun e he => by simp [w, he.1, he.2],
      weberMarginal01, weberMarginal10]
    funext i
    fin_cases i <;> simp [w, hne, hne.symm]

-- `(1, 1)` is not in the Weber set: its coordinates add up to `2`, not to the worth `1` of the
-- grand coalition.
example : ![1, 1] ∉ weberSet (unanimity (univ : Finset (Fin 2))) := by
  intro h
  have hsum := weberSet_sum_eq _ h
  rw [unanimity_charFun (by decide)] at hsum
  simp [Fin.sum_univ_two] at hsum
