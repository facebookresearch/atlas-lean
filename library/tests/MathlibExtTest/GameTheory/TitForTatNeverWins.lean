/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TitForTatNeverWins
import Mathlib.Tactic

/-!
# Tests for tit-for-tat never winning a match

The examples take the payoffs $(T, R, P, S) = (5, 3, 1, 0)$ and $10$ rounds. Two copies of
tit-for-tat both cooperate in every round and get $30$ each; against a player who defects in every
round, tit-for-tat gets $9$ and the defector $14$, the difference $T - S = 5$ of the identity. In a
round robin of two copies of tit-for-tat and the defector the totals are $39$, $39$ and $28$, so
that tit-for-tat has the highest total although it wins no match.

The examples on two copies assume that each plays tit-for-tat against the other's actions; every
other hypothesis is proved.
-/

open Finset MathlibExt.GameTheory.RepeatedPrisonersDilemma MathlibExt.GameTheory.TitForTatNeverWins

namespace MathlibExtTest.GameTheory.TitForTatNeverWins

-- The payoffs (T, R, P, S) = (5, 3, 1, 0).
private def pd : Payoffs := ⟨5, 3, 1, 0⟩

/-- When two copies of tit-for-tat meet, each playing tit-for-tat against the other's actions
`a` and `b`, both cooperate in every round, and each copy gets $30$ in $10$ rounds. -/
example (a b : ℕ → Bool) (ha : a = titForTat b) (hb : b = titForTat a) :
    (∀ t, a t = true ∧ b t = true) ∧ ∑ t ∈ range 10, pd.stage (a t) (b t) = 30 := by
  have h : ∀ t, a t = true ∧ b t = true := by
    intro t
    induction t with
    | zero =>
      constructor
      · rw [ha]; rfl
      · rw [hb]; rfl
    | succ t ih =>
      have h1 : a (t + 1) = b t := by rw [ha]; rfl
      have h2 : b (t + 1) = a t := by rw [hb]; rfl
      exact ⟨h1.trans ih.2, h2.trans ih.1⟩
  refine ⟨h, ?_⟩
  simp only [fun t => (h t).1, fun t => (h t).2]
  simp [pd, Payoffs.stage]
  norm_num

/-- Against a player who defects in every round, tit-for-tat gets $9$ and the defector $14$ in
$10$ rounds; the difference is $T - S = 5$. -/
example : ∑ t ∈ range 10, pd.stage (titForTat (fun _ => false) t) false = 9 ∧
    ∑ t ∈ range 10, pd.stage false (titForTat (fun _ => false) t) = 14 := by
  constructor <;> simp [sum_range_succ, titForTat, pd, Payoffs.stage] <;> norm_num

/-- In the round robin of two copies of tit-for-tat and the defector, with $10$ rounds per match,
tit-for-tat totals $30 + 9 = 39$ and the defector $14 + 14 = 28$: tit-for-tat has the highest total
and wins none of its matches. -/
example : ∑ t ∈ range 10, pd.stage (titForTat (fun _ => true) t) true +
      ∑ t ∈ range 10, pd.stage (titForTat (fun _ => false) t) false = 39 ∧
    2 * ∑ t ∈ range 10, pd.stage false (titForTat (fun _ => false) t) = 28 ∧
    ∑ t ∈ range 10, pd.stage (titForTat (fun _ => false) t) false ≤
      ∑ t ∈ range 10, pd.stage false (titForTat (fun _ => false) t) := by
  refine ⟨?_, ?_, sum_stage_le pd (by simp [pd]) _ 10⟩ <;>
    simp [sum_range_succ, titForTat, pd, Payoffs.stage] <;> norm_num

/-- For every sequence of the opponent's actions and $10$ rounds, the opponent's total minus that
of tit-for-tat is $5$ when the opponent defected in the last round, and $0$ otherwise. -/
example (o : ℕ → Bool) :
    ∑ t ∈ range 10, pd.stage (o t) (titForTat o t) -
        ∑ t ∈ range 10, pd.stage (titForTat o t) (o t) = if o 9 then 0 else 5 := by
  rw [sum_stage_sub_sum_stage]
  simp [titForTat, pd]

end MathlibExtTest.GameTheory.TitForTatNeverWins
