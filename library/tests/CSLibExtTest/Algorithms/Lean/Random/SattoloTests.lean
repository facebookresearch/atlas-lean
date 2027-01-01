/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.Sattolo
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for Sattolo's shuffle

The examples check that for $3$ cards the two sequences of draws give two different permutations
that move every card; that for $52$ cards every sequence of draws moves every card; and that for
$4$ cards the identity has probability $0$ and the rotation by one position probability $1/6$. No
example assumes a hypothesis.
-/

namespace Cslib.Algorithms.Lean.Sattolo

open PMF Equiv Equiv.Perm

/-- For $3$ cards, the draws $(0, 0)$ and $(0, 1)$ give two different permutations, and both move
every card. -/
example : sattolo (m := 2) (fun _ => ⟨0, by omega⟩) ≠ sattolo (fun k => ⟨k, by omega⟩) ∧
    (∀ x, sattolo (m := 2) (fun _ => ⟨0, by omega⟩) x ≠ x) ∧
    ∀ x, sattolo (m := 2) (fun k => ⟨k, by omega⟩) x ≠ x := by
  decide

/-- For $52$ cards, every sequence of draws moves every card. -/
example (d : (k : Fin 51) → Fin (k + 1)) (x : Fin 52) : sattolo d x ≠ x := by
  have hc := (sattolo_cycleType d).2 (by norm_num)
  have hs : (sattolo d).support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← sum_cycleType, hc]
    simp
  rw [← mem_support, hs]
  exact Finset.mem_univ x

/-- For $4$ cards, the identity has probability $0$. -/
example : (uniformFintype ((k : Fin 3) → Fin (k + 1))).map sattolo 1 = 0 := by
  rw [sattolo_law (by norm_num), ite_eq_right (by simp)]

/-- For $4$ cards, the rotation by one position has probability $1/6$. -/
example : (uniformFintype ((k : Fin 3) → Fin (k + 1))).map sattolo (finRotate 4) = 6⁻¹ := by
  rw [sattolo_law (by norm_num), ite_eq_left (cycleType_finRotate (n := 2))]
  norm_num [Nat.factorial]

end Cslib.Algorithms.Lean.Sattolo
