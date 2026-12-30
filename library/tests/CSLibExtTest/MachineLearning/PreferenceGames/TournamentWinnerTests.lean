/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceGames.TournamentWinner
import Cslib.Probability.PMF
import Mathlib.Tactic

/-! # Tests for the von Neumann winner of a random tournament

* On three answers, the cyclic tournament in which $0$ beats $1$, $1$ beats $2$ and $2$ beats $0$
  has the uniform policy as its only von Neumann winner, which charges all three answers.
* On three answers, the set of all answers and the singleton $\{0\}$ are each the support for $2$
  tournaments; on $4$ answers, the set $\{0, 1\}$ is the support for none.
* On five answers, there are $1024$ tournaments, the set $\{0, 1, 2\}$ is the support for $64$ of
  them, and the von Neumann winner charges $5/2$ answers on average.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.MachineLearning.PreferenceGame.TournamentWinner

open Finset
open Cslib.MachineLearning.PreferenceGame.TournamentWinner
open Cslib.MachineLearning.PreferenceGame.Unregularized (IsVonNeumannWinner
  isVonNeumannWinner_iff_forall_pure)
open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (IsTournament)

-- The cyclic tournament on three answers: `i` beats `i + 1`.
private def cyc : Fin 3 → Fin 3 → Bool := fun i j => decide (j = i + 1)

private lemma isTournament_cyc : IsTournament cyc := by
  unfold IsTournament cyc; decide

/-- On three answers, the cyclic tournament has the uniform policy as its only von Neumann winner,
and this winner charges all three answers. -/
example : (∀ π : PMF (Fin 3), IsVonNeumannWinner (tournamentPreference cyc) π ↔
      π = Cslib.Probability.PMF.uniformOfFintype (Fin 3)) ∧
    #{i | Cslib.Probability.PMF.uniformOfFintype (Fin 3) i ≠ 0} = 3 := by
  have hu : IsVonNeumannWinner (tournamentPreference cyc)
      (Cslib.Probability.PMF.uniformOfFintype (Fin 3)) := by
    rw [isVonNeumannWinner_iff_forall_pure]
    intro y
    have h3 : ∀ y : Fin 3, (Cslib.Probability.PMF.uniformOfFintype (Fin 3) y).toReal = 1 / 3 :=
      fun y => by simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    simp only [h3, Fin.sum_univ_three]
    fin_cases y <;> norm_num [tournamentPreference, cyc]
  obtain ⟨π₀, -, huniq⟩ := existsUnique_isVonNeumannWinner isTournament_cyc
  refine ⟨fun π => ⟨fun h => (huniq π h).trans (huniq _ hu).symm, fun h => h ▸ hu⟩, ?_⟩
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

open scoped Classical in
/-- On three answers, the set of all answers and the singleton $\{0\}$ are each the support for $2$
tournaments; on $4$ answers, the set $\{0, 1\}$ is the support for none. -/
example :
    #{T : Fin 3 → Fin 3 → Bool | IsTournament T ∧
        ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧
          ({i | π i ≠ 0} : Finset (Fin 3)) = univ} = 2 ∧
    #{T : Fin 3 → Fin 3 → Bool | IsTournament T ∧
        ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧
          ({i | π i ≠ 0} : Finset (Fin 3)) = {0}} = 2 ∧
    #{T : Fin 4 → Fin 4 → Bool | IsTournament T ∧
        ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧
          ({i | π i ≠ 0} : Finset (Fin 4)) = {0, 1}} = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_support_eq (by norm_num)]; decide
  · rw [card_support_eq (by norm_num)]; decide
  · rw [card_support_eq (by norm_num)]; decide

open scoped Classical in
/-- On five answers, there are $1024$ tournaments, the set $\{0, 1, 2\}$ is the support for $64$ of
them, and the von Neumann winner charges $5/2$ answers on average. -/
example :
    #{T : Fin 5 → Fin 5 → Bool | IsTournament T} = 1024 ∧
    #{T : Fin 5 → Fin 5 → Bool | IsTournament T ∧
        ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧
          ({i | π i ≠ 0} : Finset (Fin 5)) = {0, 1, 2}} = 64 ∧
    (∑ k ∈ range 6, (k : ℝ) * #{T : Fin 5 → Fin 5 → Bool | IsTournament T ∧
        ∃ π, IsVonNeumannWinner (tournamentPreference T) π ∧ #{i | π i ≠ 0} = k}) /
      #{T : Fin 5 → Fin 5 → Bool | IsTournament T} = 5 / 2 := by
  obtain ⟨h1, h2⟩ := mean_card_support (n := 5) (by norm_num)
  refine ⟨by rw [h1]; decide, by rw [card_support_eq (by norm_num)]; decide, ?_⟩
  rw [h2]
  norm_num

end CSLibExtTest.MachineLearning.PreferenceGame.TournamentWinner
