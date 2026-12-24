/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.VolunteeringDilemma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.VolunteeringDilemma
open Convexity (StdSimplex)
open MathlibExt.GameTheory.MixedNashExistence (expectedPayoff IsMixedNash)

namespace MathlibExtTest.GameTheory.VolunteeringDilemma

-- Nobody volunteers: zero even for a nonvolunteer. Exactly one volunteer earns less than
-- the free rider. Bool profiles designate the actual moves, rather than random types.
example : reward (0 : Fin 2) ![false, false] = 0 ∧ reward (0 : Fin 2) ![true, false] = 1000 ∧
    reward (1 : Fin 2) ![true, false] = 1500 := by
  norm_num [reward, show (![false, false] : Fin 2 → Bool) = (fun _ => false) by decide,
    show (![true, false] : Fin 2 → Bool) ≠ (fun _ => false) by decide]

/-- The distribution on the two actions that volunteers with probability `p`. -/
private noncomputable def bern (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : StdSimplex ℝ Bool :=
  StdSimplex.duple true false h0 (sub_nonneg.mpr h1) (add_sub_cancel p 1)

-- Heterogeneous independent probabilities: if player 0 abstains, two distinct opponents
-- volunteer with probabilities 1/2 and 1/3, so player 0 earns 1000 in expectation.
example : expectedPayoff (fun i a => reward i a)
    ![bern 0 le_rfl zero_le_one, bern (1 / 2) (by norm_num) (by norm_num),
      bern (1 / 3) (by norm_num) (by norm_num)] (0 : Fin 3) = 1000 := by
  rw [expected_eq]; norm_num [Fin.prod_univ_succ, bern]

-- Against the two-person equilibrium probability even a non-equilibrium unilateral mixture
-- earns precisely the volunteer's reward. This checks indifference against all mixed moves.
example (τ : StdSimplex ℝ Bool) : expectedPayoff (fun i a => reward i a)
    (Function.update (fun _ : Fin 2 => bern (2 / 3) (by norm_num) (by norm_num)) 0 τ) 0 =
      1000 := by
  rw [expected_deviation]; norm_num [bern]; ring

-- Both pure symmetric profiles fail with rivals, whereas a lone player volunteers for sure.
example : IsMixedNash (fun i a => reward i a) (fun _ : Fin 1 => StdSimplex.single true) ∧
    ¬ IsMixedNash (fun i a => reward i a) (fun _ : Fin 2 => StdSimplex.single false) ∧
    ¬ IsMixedNash (fun i a => reward i a) (fun _ : Fin 2 => StdSimplex.single true) := by
  have one : rate 1 = 1 := by norm_num [rate]
  rw [symmetricEquilibrium_iff (n := 1) (by decide), symmetricEquilibrium_iff (n := 2) (by decide),
    symmetricEquilibrium_iff (n := 2) (by decide), one, rate_two]
  norm_num

end MathlibExtTest.GameTheory.VolunteeringDilemma
