/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.GroupAction.DoubleCosetRank

/-!
# Tests for the rank-two criterion
-/

open MulAction

-- The smallest nontrivial symmetric action has two double cosets.
example :
    let H := stabilizer (Equiv.Perm (Fin 2)) (0 : Fin 2)
    Nat.card (DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin 2))) H) = 2 := by
  exact (stabilizer_doubleCoset_rank (Equiv.Perm (Fin 2)) 0).2.mpr
    (Equiv.Perm.isMultiplyPretransitive _ _)

-- In the natural action of S₃, the transposition of 0 and 1 represents the orbit of 1.
example :
    let H := stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    ∃ e : DoubleCoset.Quotient (H : Set (Equiv.Perm (Fin 3))) H ≃ orbitRel.Quotient H (Fin 3),
      e (DoubleCoset.mk H H (Equiv.swap 0 1)) = Quotient.mk (orbitRel H (Fin 3)) 1 := by
  obtain ⟨e, he⟩ := (stabilizer_doubleCoset_rank (Equiv.Perm (Fin 3)) (0 : Fin 3)).1
  exact ⟨e, by rw [he, Equiv.Perm.smul_def, Equiv.swap_apply_left]⟩

-- The regular action of S₃ does not have rank two.
example :
    let G := Equiv.Perm (Fin 3)
    let H := stabilizer G (1 : G)
    Nat.card (DoubleCoset.Quotient (H : Set G) H) ≠ 2 := by
  intro G H h
  have ht := (stabilizer_doubleCoset_rank G (1 : G)).2.mp h
  obtain ⟨g, hg, hswap⟩ := is_two_pretransitive_iff.mp ht
    (show (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 by decide)
    (show (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 by decide)
  have hg' : g = 1 := (mul_one g).symm.trans hg
  rw [hg', one_smul] at hswap
  exact (show Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 by decide) hswap
