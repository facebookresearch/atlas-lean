/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PreferenceGames.CopiesOfAnswers

/-!
# Tests for copies of answers

Three meanings $0, 1, 2$ with preferences $P(0, 1) = P(0, 2) = 3/5$ and $P(1, 2) = 7/10$ (and
$P(b, a) = 1 - P(a, b)$, $P(a, a) = 1/2$). Meaning $0$ beats both others, so the point mass at
$0$ is the only Nash policy.

* With one text per meaning, the text of meaning $0$ has the largest mean win rate.
* With one text for meanings $0$ and $1$ and three copies of meaning $2$, the text of meaning $1$
  has the largest mean win rate, $3/5$, against $29/50$ for the text of meaning $0$; the Nash
  policies on texts are still the laws whose image is the point mass at $0$.
* With enough copies of meaning $2$, every copy of meaning $1$ has a strictly larger mean win rate
  than every text with a different meaning.
* Two copies of a meaning: the uniform law on the two copies of a Condorcet winner is a Nash
  policy on texts.
-/

open Finset Cslib.MachineLearning.PreferenceGame
open Cslib.MachineLearning.PreferenceGame.CopiesOfAnswers

namespace CSLibExtTest.MachineLearning.PreferenceGames.CopiesOfAnswers

/-- The preferences between the three meanings. -/
noncomputable def pref : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 3 / 5, 3 / 5], ![2 / 5, 1 / 2, 7 / 10], ![2 / 5, 3 / 10, 1 / 2]]

/-- The preferences are antisymmetric. -/
theorem pref_antisymm (a b : Fin 3) : pref a b + pref b a = 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [pref]

/-- **The Nash policy.** The point mass at meaning `0` is the only Nash policy on meanings. -/
theorem nash_meanings (π : PMF (Fin 3)) :
    Unregularized.IsVonNeumannWinner pref π ↔ π = PMF.pure 0 :=
  Unregularized.isVonNeumannWinner_iff_eq_pure pref_antisymm (y := 0)
    fun y hy => by fin_cases y <;> first | exact absurd rfl hy | norm_num [pref]

/-- **One text per meaning.** The text of meaning `0` has a larger mean win rate than the others. -/
theorem one_text_each :
    meanWinRate pref id 1 < meanWinRate pref id 0 ∧
      meanWinRate pref id 2 < meanWinRate pref id 0 := by
  simp only [meanWinRate, Fin.sum_univ_three, id, Fintype.card_fin]
  norm_num [pref]

/-- The texts of the second example: one for meanings `0` and `1`, three copies of meaning `2`. -/
def copies : Fin 5 → Fin 3 := ![0, 1, 2, 2, 2]

/-- **Three copies of meaning `2`.** The text of meaning `1` has the largest mean win rate, `3/5`,
and the text of meaning `0` has `29/50`. -/
theorem three_copies :
    meanWinRate pref copies 1 = 3 / 5 ∧ meanWinRate pref copies 0 = 29 / 50 ∧
      ∀ y, y ≠ 1 → meanWinRate pref copies y < meanWinRate pref copies 1 := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · simp only [meanWinRate, Fin.sum_univ_five, Fintype.card_fin]
    norm_num [pref, copies]
  · simp only [meanWinRate, Fin.sum_univ_five, Fintype.card_fin]
    norm_num [pref, copies]
  · fin_cases y
    · simp only [meanWinRate, Fin.sum_univ_five, Fintype.card_fin]
      norm_num [pref, copies]
    · exact absurd rfl hy
    all_goals
      simp only [meanWinRate, Fin.sum_univ_five, Fintype.card_fin]
      norm_num [pref, copies]

/-- **The Nash policies on texts do not move.** With three copies of meaning `2`, a law on the
texts is a Nash policy for the preferences between texts if and only if its image on the
meanings is the point mass at `0`. -/
theorem nash_texts (ν : PMF (Fin 5)) :
    Unregularized.IsVonNeumannWinner (fun y y' => pref (copies y) (copies y')) ν ↔
      ν.map copies = PMF.pure 0 := by
  have hsurj : Function.Surjective copies := fun x => by
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rw [(isVonNeumannWinner_copies hsurj).1 ν, nash_meanings]

/-- **Enough copies of meaning `2`.** Meaning `1` is preferred
to meaning `2` more than every other meaning is, so with enough copies of meaning `2` every copy of
meaning `1` has a strictly larger mean win rate than every text with a different meaning. -/
theorem enough_copies :
    ∃ K : ℝ, ∀ {Y : Type} [Fintype Y] (f : Y → Fin 3),
      K * ((univ.filter fun y => f y ≠ 2).card : ℝ) < (univ.filter fun y => f y = 2).card →
      ∀ y y', f y = 1 → f y' ≠ 1 → meanWinRate pref f y' < meanWinRate pref f y :=
  copies_change_mean_winner fun x' hx' => by
    fin_cases x'
    · norm_num [pref]
    · exact absurd rfl hx'
    · norm_num [pref]

/-- The preferences between two meanings, the first a Condorcet winner. -/
noncomputable def pref2 : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 3 / 5], ![2 / 5, 1 / 2]]

/-- The uniform law on the two copies `0, 1` of meaning `0`. -/
noncomputable def twoCopies : PMF (Fin 3) :=
  PMF.ofFintype ![1 / 2, 1 / 2, 0] (by simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])

/-- **Two copies of a meaning.** With the texts `0, 1` of meaning `0` and the text `2` of meaning
`1`, the uniform law on the two copies of meaning `0` is a Nash policy on texts, since its image
is the point mass at the Condorcet winner. -/
theorem two_copies :
    Unregularized.IsVonNeumannWinner (fun y y' => pref2 (![0, 0, 1] y) (![0, 0, 1] y'))
      twoCopies := by
  have hsurj : Function.Surjective (![0, 0, 1] : Fin 3 → Fin 2) := fun x => by
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have himage : twoCopies.map (![0, 0, 1] : Fin 3 → Fin 2) = PMF.pure 0 := by
    ext x
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    fin_cases x <;> simp [twoCopies, PMF.pure_apply, ENNReal.inv_two_add_inv_two]
  rw [(isVonNeumannWinner_copies hsurj).1, himage]
  refine (Unregularized.isVonNeumannWinner_pure_iff (fun a b => ?_) 0).2 fun y hy => ?_
  · fin_cases a <;> fin_cases b <;> norm_num [pref2]
  · fin_cases y
    · exact absurd rfl hy
    · norm_num [pref2]

end CSLibExtTest.MachineLearning.PreferenceGames.CopiesOfAnswers
