/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.CyclicPollution
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory MixedNashExistence CyclicPollution Set

namespace MathlibExtTest.GameTheory.CyclicPollution

private noncomputable def mix (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : StdSimplex ℝ (Fin 2) :=
  .duple 0 1 hr.1 (sub_nonneg.mpr hr.2) (by ring)
private theorem w (r : ℝ) (hr) : (mix r hr).weights 0 = r := by simp [mix, StdSimplex.weights_duple]

-- A fully mixed equilibrium with four different probabilities, not a common lottery at four sites.
example : let a := mix (1 / 2) (by constructor <;> norm_num)
    let b := mix (3 / 4) (by constructor <;> norm_num)
    let c := mix (2 / 3) (by constructor <;> norm_num)
    let d := mix (4 / 9) (by constructor <;> norm_num)
    let σ := ![a, b, c, d]
    IsMixedNash payoff σ ∧ ∀ i, expectedPayoff payoff σ i = -1 := by
  intro a b c d σ
  have h := family_counts σ (by norm_num [σ, a, c, w]) (by norm_num [σ, b, d, w])
  exact ⟨(nash_iff σ).mpr (by norm_num [σ, a, b, c, d, w]), h.1⟩

-- Two certain polluters can be adjacent at the upper-count equilibrium. Reordering that same
-- multiset with the certain polluters opposite one another destroys equilibrium.
example : let x := mix 1 (by constructor <;> norm_num)
    let y := mix (1 / 3) (by constructor <;> norm_num)
    let σ := ![x, x, y, y]
    IsMixedNash payoff σ ∧ (∑ i, (σ i).weights 0) = 8 / 3 ∧
      ¬ IsMixedNash payoff ![x, y, x, y] := by
  intro x y σ; norm_num [nash_iff, σ, x, y, w, Fin.sum_univ_four]

-- Deterministic best responses are covered as actual lotteries. The alternating profile has
-- two polluters, strictly fewer than the lower endpoint of the opposite-product family.
example : let x : StdSimplex ℝ (Fin 2) := .single 0
    let y : StdSimplex ℝ (Fin 2) := .single 1
    let σ := ![x, y, x, y]
    IsMixedNash payoff σ ∧ expectedPayoff payoff σ 0 = 0 ∧ expectedPayoff payoff σ 1 = -1 := by
  intro x y σ
  norm_num [nash_iff, expected, σ, x, y, StdSimplex.weights_single, Finsupp.single_apply]

-- At the lower endpoint the common lottery exists and gives exactly the claimed minimum.
example : ∃ x : StdSimplex ℝ (Fin 2), IsMixedNash payoff (fun _ => x) ∧
    (∑ _ : Fin 4, x.weights 0) = 4 * Real.sqrt (1 / 3) := by
  let r := Real.sqrt (1 / 3); have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by norm_num)⟩
  refine ⟨mix r hr, (symmetric_iff _).mpr (w r hr), ?_⟩
  simp [w, r]

#print axioms MathlibExt.GameTheory.CyclicPollution.nash_iff
#print axioms MathlibExt.GameTheory.CyclicPollution.unique_completion
#print axioms MathlibExt.GameTheory.CyclicPollution.family_counts

end MathlibExtTest.GameTheory.CyclicPollution
