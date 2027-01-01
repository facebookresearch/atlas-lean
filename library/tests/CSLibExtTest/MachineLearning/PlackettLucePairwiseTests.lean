/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PlackettLucePairwise
import Mathlib.Tactic

/-!
# Tests for the pairwise marginals of the Plackett–Luce model

Three responses `0, 1, 2` with weights `1, 2, 3` (the reward is the logarithm of the weight).
The rankings that put response `1` above response `2` are `0, 1, 2`, `1, 0, 2` and `1, 2, 0`,
with Plackett–Luce probabilities `1/15`, `1/12` and `1/4`. Their sum, computed ranking by ranking,
is `2/5 = 2 / (2 + 3)`, the Bradley–Terry preference that the theorem gives. For two responses the
theorem gives the probability of the identity ranking, as `plackettLuce_two` does.
-/

open Cslib.MachineLearning Finset
open scoped BigOperators

namespace CSLibExtTest.MachineLearning.PlackettLucePairwise

/-- The reward `log (k + 1)` of the response `k`, so that the weight `exp (r (x, k))` is
`k + 1`. -/
noncomputable def r3 : Unit × Fin 3 → ℝ := fun p => Real.log ((p.2 : ℕ) + 1)

private theorem exp_r3 (k : Fin 3) : Real.exp (r3 ((), k)) = (k : ℕ) + 1 := by
  rw [r3, Real.exp_log (by positivity)]

-- The three rankings with response `1` above response `2`.
private theorem filter_eq :
    univ.filter (fun τ : Equiv.Perm (Fin 3) => τ.symm 1 < τ.symm 2) =
      {1, Equiv.swap 0 1, finRotate 3} := by
  decide

private theorem Ici_zero : Ici (0 : Fin 3) = {0, 1, 2} := by decide
private theorem Ici_one : Ici (1 : Fin 3) = {1, 2} := by decide
private theorem Ici_two : Ici (2 : Fin 3) = {2} := by decide

-- The Plackett–Luce probability of a ranking of the three responses, from the weights.
private theorem plackettLuce_r3 (τ : Equiv.Perm (Fin 3)) :
    plackettLuce r3 () id τ =
      ((τ 0 : ℕ) + 1) / (((τ 0 : ℕ) + 1) + ((τ 1 : ℕ) + 1) + ((τ 2 : ℕ) + 1)) *
        (((τ 1 : ℕ) + 1) / (((τ 1 : ℕ) + 1) + ((τ 2 : ℕ) + 1))) := by
  rw [plackettLuce, Fin.prod_univ_three, Ici_zero, Ici_one, Ici_two]
  simp only [id, exp_r3, sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), sum_singleton]
  rw [div_self (by positivity), mul_one]
  ring

-- By enumeration: the three rankings have probabilities `1/15`, `1/12` and `1/4`, which add up
-- to `2/5`.
example : ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin 3) => τ.symm 1 < τ.symm 2),
    plackettLuce r3 () id τ = 2 / 5 := by
  rw [filter_eq, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    plackettLuce_r3, plackettLuce_r3, plackettLuce_r3]
  have h1 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 3) 1) 1 = 0 ∧
      (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have h2 : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  simp only [Equiv.Perm.coe_one, id]
  norm_num

-- The theorem gives the same value: the Bradley–Terry preference `2 / (2 + 3)` of response `1`
-- over response `2`.
example : ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin 3) => τ.symm 1 < τ.symm 2),
    plackettLuce r3 () id τ = 2 / 5 := by
  rw [sum_plackettLuce_ranked_before_eq_bradleyTerry r3 () id (by decide), bradleyTerry]
  simp only [id, exp_r3]
  norm_num

-- For two responses, the theorem gives the probability of the identity ranking, the
-- Bradley–Terry preference of `plackettLuce_two`.
example {X Y : Type*} (r : X × Y → ℝ) (x : X) (y : Fin 2 → Y) :
    ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin 2) => τ.symm 0 < τ.symm 1),
      plackettLuce r x y τ = plackettLuce r x y 1 := by
  rw [sum_plackettLuce_ranked_before_eq_bradleyTerry r x y (by decide), plackettLuce_two]
  rfl

end CSLibExtTest.MachineLearning.PlackettLucePairwise
