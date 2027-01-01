/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Extension
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! # Tests for completing matchings -/

open Equiv Equiv.Perm
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

-- At a ternary constraint each signal has only one arm. Its closing gap must
-- still be available to join the side sectors left apart by the selected arm.
example :
    ∃ a : Perm (Fin 3 × Fin 5), (∀ i, a i = i ∨ a i = wheels 1 i) ∧
      (a * gate (finRotate 3)).IsCycleOn Set.univ := by
  have hb : Assignment (finRotate 3) 1 (fun i => i = 0) := by
    refine ⟨fun _ => Iff.rfl, fun i => ⟨0, ⟨?_, rfl⟩, fun _ h => h.2⟩⟩
    fin_cases i
    · exact .rfl
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  apply matching_of_assignment hb
  · intro r hg _ i j
    have path (k : Fin 3) : r 0 k := by
      fin_cases k
      · exact r.refl' _
      · exact hg 0
      · exact r.trans' (hg 0) (hg 1)
    exact r.trans' (r.symm' (path i)) (path j)
  · exact fun _ _ he _ _ => sameCycle_one.mp he

-- With one unary constraint, the selected main wheel joins the center and
-- both sides before any auxiliary exchange.
example :
    ∃ a : Perm (Fin 1 × Fin 5), (∀ i, a i = i ∨ a i = wheels 1 i) ∧
      (a * gate 1).IsCycleOn Set.univ := by
  have hb : Assignment (1 : Perm (Fin 1)) 1 (fun _ => True) :=
    ⟨fun _ => Iff.rfl, fun i => ⟨i, ⟨.rfl, trivial⟩, fun _ _ => Subsingleton.elim ..⟩⟩
  apply matching_of_assignment hb
  · intro r _ _ i j
    rw [Subsingleton.elim i j]
  · exact fun _ _ _ _ _ => Subsingleton.elim ..
