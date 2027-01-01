/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InducedPermutations
import Mathlib.Tactic.FinCases

-- Injectively marking points of a rigid relation cannot induce a nontrivial label permutation.
example (p : Equiv.Perm (Fin 3)) (hp : p ∈ Equiv.Perm.inducedOn (· < ·) (id : Fin 3 → Fin 3)) :
    p = 1 := by
  obtain ⟨g, h, hi⟩ := hp
  have hmono : StrictMono g := fun {i j} hij => (h i j).2 hij
  have he : ∀ i : Fin 3, g i = i := by
    have h01 := hmono (show (0 : Fin 3) < 1 by decide)
    have h12 := hmono (show (1 : Fin 3) < 2 by decide)
    have g0 : (g 0).val = 0 := by omega
    have g1 : (g 1).val = 1 := by omega
    have g2 : (g 2).val = 2 := by omega
    intro i
    fin_cases i
    · exact Fin.ext g0
    · exact Fin.ext g1
    · exact Fin.ext g2
  exact Equiv.ext fun i => (hi i).symm.trans (he i)
