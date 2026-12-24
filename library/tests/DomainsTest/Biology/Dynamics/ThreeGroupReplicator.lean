/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ThreeGroupReplicator

/-!
# Tests for the three-group replicator

The cube centre checks the signs of the payoff differences. The equilibrium at parameter
zero lies inside the cube, whereas the formula at parameter ten gives a boundary point.
-/

open Set Domains.Biology.Dynamics.ThreeGroupReplicator

example : reducedField (game 0) ![1 / 2, 1 / 2, 1 / 2] = ![-7 / 4, 0, 7 / 8] := by
  rw [reducedField_game]
  norm_num

example : (∀ i, (![521 / 1007, 185 / 1007, 545 / 2014] : Fin 3 → ℝ) i ∈ Ioo 0 1) ∧
    reducedField (game 0) ![521 / 1007, 185 / 1007, 545 / 2014] = 0 := by
  rw [interior_equilibrium_iff (by norm_num [mem_Ioo])]
  norm_num

example : reducedField (game 10) ![1 / 2, 0, 0] = 0 := by
  rw [reducedField_game]
  funext i
  fin_cases i <;> norm_num

example {p : ℝ → Fin 3 → ℝ} (hp : ∀ t, HasDerivAt p (reducedField (game 0) (p t)) t)
    (h : p 0 = ![0, 1, 1 / 2]) (t : ℝ) : p t 0 = 0 ∧ p t 1 = 1 ∧ p t 2 ∈ Icc 0 1 := by
  have hcube : ∀ i, p 0 i ∈ Icc 0 1 := by
    intro i
    rw [h]
    fin_cases i <;> norm_num [mem_Icc]
  have hinv := cube_invariant (game 0) isPreconnected_univ (fun r _ => hp r)
    (mem_univ 0) (mem_univ t) hcube
  exact ⟨(hinv 0).2.1 (by simp [h]), (hinv 1).2.2 (by simp [h]), (hinv 2).1⟩
