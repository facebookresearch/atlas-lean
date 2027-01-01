/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FictitiousPlayMatchingPennies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for fictitious play in matching pennies

The examples give the duality gap of the average strategies of every fictitious play after `1`,
`2` and `7` rounds, the first rounds of the two plays, their duality gaps after `100`, `12` and
`13` rounds, and the duality gap `2` of the pure profile `(0, 0)`. Every hypothesis is proved,
except that the first three examples take a fictitious play as hypothesis. -/

open Finset Matrix Convexity
open Cslib.MachineLearning.FollowTheLeader (IsFictitiousPlay)
open MathlibExt.GameTheory.MatrixGameCycling (dualityGap dualityGap_matchingPennies_single)
open MathlibExt.GameTheory.CumulativeBestResponse (empiricalStrategy empiricalStrategy_weights)
open MathlibExt.GameTheory.SupportEnumeration (realMatrix matchingPenniesA)
open Cslib.MachineLearning.FictitiousPlayMatchingPennies

namespace CSLibExtTest.MachineLearning.FictitiousPlayMatchingPennies

-- The matrix of matching pennies with real entries.
local notation "MP" => Matrix.of (realMatrix matchingPenniesA)

/-- After one round, every fictitious play has duality gap `2`: the two bounds agree. -/
example {row col : ℕ → Fin 2} (h : IsFictitiousPlay MP row col) :
    dualityGap MP (empiricalStrategy one_pos fun s : Fin 1 => row s)
      (empiricalStrategy one_pos fun s : Fin 1 => col s) = 2 := by
  have h1 := two_div_le_dualityGap h one_pos
  have h2 := (dualityGap_le h one_pos).1 1 (by norm_num)
  norm_num at h1 h2 ⊢
  linarith

/-- After two rounds, every fictitious play has duality gap `1`. -/
example {row col : ℕ → Fin 2} (h : IsFictitiousPlay MP row col) :
    dualityGap MP (empiricalStrategy two_pos fun s : Fin 2 => row s)
      (empiricalStrategy two_pos fun s : Fin 2 => col s) = 1 := by
  have h1 := two_div_le_dualityGap h two_pos
  have h2 := (dualityGap_le h two_pos).1 1 (by norm_num)
  norm_num at h1 h2
  linarith

/-- After seven rounds, every fictitious play has duality gap between `2 / 7` and `6 / 7`. -/
example {row col : ℕ → Fin 2} (h : IsFictitiousPlay MP row col) :
    2 / 7 ≤ dualityGap MP (empiricalStrategy (by norm_num : 0 < 7) fun s : Fin 7 => row s)
        (empiricalStrategy (by norm_num : 0 < 7) fun s : Fin 7 => col s) ∧
      dualityGap MP (empiricalStrategy (by norm_num : 0 < 7) fun s : Fin 7 => row s)
        (empiricalStrategy (by norm_num : 0 < 7) fun s : Fin 7 => col s) ≤ 6 / 7 := by
  have h1 := two_div_le_dualityGap h (by norm_num : 0 < 7)
  have h2 := (dualityGap_le h (by norm_num : 0 < 7)).1 3 (by norm_num)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- The first eight rounds of the play with repetition. -/
example : (List.range 8).map (fun t => (tieRulePlay true t).2) =
    [(0, 0), (0, 1), (0, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 0)] := by
  decide

/-- The differences of the counts in the play with repetition before rounds `6` and `12`. -/
example : (tieRulePlay true 6).1 = (-4, 0) ∧ (tieRulePlay true 12).1 = (0, -6) := by
  decide

/-- The first ten pairs of actions of the play with switching. Rounds `0` and `8` differ, while
rounds `1` and `9` agree. -/
example : (List.range 10).map (fun t => (tieRulePlay false t).2) =
    [(0, 0), (0, 1), (1, 1), (1, 1), (1, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 1)] := by
  decide

/-- With switching, rounds `1` and `9` and rounds `2` and `1002` agree. -/
example : (tieRulePlay false 9).2 = (tieRulePlay false 1).2 ∧
    (tieRulePlay false 1002).2 = (tieRulePlay false 2).2 := by
  refine ⟨tieRulePlay_false_add_eight le_rfl, ?_⟩
  have key : ∀ n : ℕ, (tieRulePlay false (2 + 8 * n)).2 = (tieRulePlay false 2).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 + 8 * (n + 1) = 2 + 8 * n + 8 by ring,
        tieRulePlay_false_add_eight (by omega), ih]
  exact key 125

/-- With switching, the duality gap after `100` rounds is `1 / 50`. -/
example :
    dualityGap MP (empiricalStrategy (by norm_num : 0 < 100)
        fun s : Fin 100 => (tieRulePlay false s).2.1)
      (empiricalStrategy (by norm_num : 0 < 100) fun s : Fin 100 => (tieRulePlay false s).2.2) =
      1 / 50 := by
  rw [dualityGap_tieRulePlay_false]
  norm_num

/-- With repetition, the duality gap after `12` rounds is `1 / 2` (here `k = 3`) and after `13`
rounds `8 / 13` (here `k = 4`). -/
example :
    dualityGap MP (empiricalStrategy (by norm_num : 0 < 12)
        fun s : Fin 12 => (tieRulePlay true s).2.1)
      (empiricalStrategy (by norm_num : 0 < 12) fun s : Fin 12 => (tieRulePlay true s).2.2) =
      1 / 2 ∧
    dualityGap MP (empiricalStrategy (by norm_num : 0 < 13)
        fun s : Fin 13 => (tieRulePlay true s).2.1)
      (empiricalStrategy (by norm_num : 0 < 13) fun s : Fin 13 => (tieRulePlay true s).2.2) =
      8 / 13 := by
  refine ⟨?_, ?_⟩
  · rw [(dualityGap_tieRulePlay_true (by norm_num : 0 < 12)).1 3 (by norm_num) (by norm_num)]
    norm_num
  · rw [(dualityGap_tieRulePlay_true (by norm_num : 0 < 13)).1 4 (by norm_num) (by norm_num)]
    norm_num

-- The average strategy of one round is the point mass at the action of that round.
private lemma empiricalStrategy_one (a : Fin 2) :
    (empiricalStrategy one_pos fun _ : Fin 1 => a) = StdSimplex.single a := by
  ext j
  rw [empiricalStrategy_weights]
  by_cases h : a = j
  · subst h
    simp [StdSimplex.single]
  · simp [StdSimplex.single, h]

/-- The duality gap `2` of the pure profile `(0, 0)` follows from the two bounds after one round
of the play with repetition. -/
example : dualityGap MP (StdSimplex.single 0) (StdSimplex.single 0) = 2 := by
  have hp := (isFictitiousPlay_tieRulePlay true).1
  have h1 := two_div_le_dualityGap hp one_pos
  have h2 := (dualityGap_le hp one_pos).1 1 (by norm_num)
  have e : ∀ s : Fin 1, (tieRulePlay true s).2 = (0, 0) := by
    intro s
    rw [Subsingleton.elim s 0]
    rfl
  simp only [e, empiricalStrategy_one] at h1 h2
  norm_num at h1 h2
  linarith

/-- The same value from the theorem on pure profiles. -/
example : dualityGap MP (StdSimplex.single 0) (StdSimplex.single 0) = 2 :=
  dualityGap_matchingPennies_single 0 0

end CSLibExtTest.MachineLearning.FictitiousPlayMatchingPennies
