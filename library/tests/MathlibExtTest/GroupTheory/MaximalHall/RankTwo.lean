/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalHall.RankTwo

open MaximalHall Matrix

example (H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) (h : IsCoatom H) :
    Nat.card H ≠ 12 := by
  intro e
  have c := seven_hall H h
  have eq := H.card_mul_index.trans seven_table.1
  rw [e] at eq c
  rw [show H.index = 14 by omega] at c
  exact (by decide : ¬ Nat.Coprime 12 14) c

example (H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11))) (h : IsCoatom H) :
    Nat.card H ≠ 30 := by
  intro e
  have c := eleven_hall H h
  have eq := H.card_mul_index.trans eleven_table.1
  rw [e] at eq c
  rw [show H.index = 22 by omega] at c
  exact (by decide : ¬ Nat.Coprime 30 22) c
