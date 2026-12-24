/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The unregularized preference game: examples

* Rock, paper, scissors on three responses: the uniform policy is a von Neumann winner, no point
  mass is one, and the value of the game is `1/2`.
* A preference of `3/4` for `true` over `false`: `true` is a Condorcet winner, so the point mass
  at `true` is the only von Neumann winner.
* Bradley–Terry preferences with a larger reward for `true`: the von Neumann winners are the
  policies that never choose `false`.
* One voter ranking `true` above `false`: the von Neumann winners of the majority preference are
  the maximal lotteries.
-/

namespace CSLibExtTest.MachineLearning.PreferenceGames.UnregularizedGame

open Cslib.MachineLearning Cslib.MachineLearning.PreferenceGame.Unregularized Convexity

/-! ### Rock, paper, scissors -/

/-- Response `i` beats response `i + 1`, modulo `3`. -/
noncomputable def rps (i j : Fin 3) : ℝ := if i = j then 1 / 2 else if j = i + 1 then 1 else 0

theorem rps_swap (i j : Fin 3) : rps i j + rps j i = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [rps]

/-- The uniform policy on three responses. -/
noncomputable def unif3 : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 3)) (by
    rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

theorem unif3_toReal (i : Fin 3) : (unif3 i).toReal = 1 / 3 := by
  rw [unif3, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]

/-- The uniform policy is a von Neumann winner of rock, paper, scissors. -/
example : IsVonNeumannWinner rps unif3 := by
  rw [isVonNeumannWinner_iff_forall_pure]
  intro i
  simp only [unif3_toReal, Fin.sum_univ_three]
  fin_cases i <;> norm_num [rps]

/-- No point mass is a von Neumann winner of rock, paper, scissors: each response loses to one. -/
example (i : Fin 3) : ¬ IsVonNeumannWinner rps (PMF.pure i) := by
  rw [isVonNeumannWinner_pure_iff rps_swap]
  fin_cases i <;> intro h
  · have := h 2 (by decide)
    norm_num [rps] at this
  · have := h 0 (by decide)
    norm_num [rps] at this
  · have := h 1 (by decide)
    norm_num [rps] at this

/-- The value of rock, paper, scissors is `1/2`. -/
example : (⨆ π : PMF (Fin 3), ⨅ π' : PMF (Fin 3), preference rps π π') = 1 / 2 :=
  (iSup_iInf_preference_eq_and_iInf_iSup_preference_eq rps_swap).1

/-! ### A Condorcet winner -/

/-- `true` is preferred to `false` with probability `3/4`. -/
noncomputable def coinPref (a b : Bool) : ℝ :=
  if a = b then 1 / 2 else if a then 3 / 4 else 1 / 4

theorem coinPref_swap (a b : Bool) : coinPref a b + coinPref b a = 1 := by
  cases a <;> cases b <;> norm_num [coinPref]

/-- The point mass at `true` is the only von Neumann winner. -/
example (π : PMF Bool) : IsVonNeumannWinner coinPref π ↔ π = PMF.pure true :=
  isVonNeumannWinner_iff_eq_pure coinPref_swap fun b hb => by
    cases b
    · norm_num [coinPref]
    · exact absurd rfl hb

/-! ### Bradley–Terry preferences -/

/-- The reward `1` for `true` and `0` for `false`, at a single prompt. -/
def reward (z : Unit × Bool) : ℝ := if z.2 then 1 else 0

/-- Under Bradley–Terry preferences, a policy is a von Neumann winner exactly when it never
chooses `false`, the response of smaller reward. -/
example (π : PMF Bool) :
    IsVonNeumannWinner (bradleyTerry reward ()) π ↔ π false = 0 := by
  rw [isVonNeumannWinner_bradleyTerry_iff]
  constructor
  · intro h
    by_contra hf
    have := h false hf true
    norm_num [reward] at this
  · intro h b hb b'
    cases b
    · exact absurd h hb
    · cases b' <;> norm_num [reward]

/-! ### Majority preferences -/

/-- The strict ranking of `Bool` with `true` above `false`. -/
def trueFirst : MathlibExt.Order.StrictTotalOrder Bool where
  lt a b := a = true ∧ b = false
  irrefl a h := by cases a <;> simp at h
  trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  total {a b} hab := by cases a <;> cases b <;> simp at hab ⊢

/-- One voter, ranking `true` above `false`. -/
def oneVoter : MathlibExt.GameTheory.SocialChoice.ArrowWanted.Profile Bool Unit :=
  fun _ => trueFirst

/-- The majority preference of that voter. -/
noncomputable def majPref (a b : Bool) : ℝ := if a = b then 1 / 2 else if a then 1 else 0

/-- For the majority preference of one voter, von Neumann winners are the maximal lotteries. -/
example (π : PMF Bool) (p : StdSimplex ℝ Bool) (hp : ∀ c, p.weights c = (π c).toReal) :
    IsVonNeumannWinner majPref π ↔
      MathlibExt.GameTheory.SocialChoice.IsMaximalLottery oneVoter p := by
  refine isVonNeumannWinner_iff_isMaximalLottery oneVoter (fun a => by simp [majPref])
    (fun a b hab => ?_) hp
  cases a <;> cases b
  · exact absurd rfl hab
  · have : IsEmpty {v : Unit // (oneVoter v).lt false true} :=
      ⟨fun v => absurd (show false = true ∧ true = false from v.2).1 Bool.false_ne_true⟩
    simp [majPref]
  · have : Unique {v : Unit // (oneVoter v).lt true false} :=
      { default := ⟨(), show true = true ∧ false = false from ⟨rfl, rfl⟩⟩
        uniq := fun _ => rfl }
    simp [majPref]
  · exact absurd rfl hab

end CSLibExtTest.MachineLearning.PreferenceGames.UnregularizedGame
