/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.NoncommutativeBalogSzemerediGowers
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-commutative Balog–Szemerédi–Gowers test

Two transpositions in the symmetric group on three letters give a set with energy six.
The theorem gives a symmetric witness with a nonempty symmetric covering set and a translate
containing one of the transpositions.
-/

namespace MathlibExtTest.GraphTheory.NoncommutativeBalogSzemerediGowers

open WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers
open scoped Pointwise

private def transpositions : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 1 2}

example : ∃ H X : Finset (Equiv.Perm (Fin 3)),
    H⁻¹ = H ∧ X⁻¹ = X ∧ X.Nonempty ∧ X ⊆ H * H ∧ H * H ⊆ X * H ∧
    ∃ g : Equiv.Perm (Fin 3), ((g • H) ∩ transpositions).Nonempty := by
  have hcard : transpositions.card = 2 := by decide
  have henergy : transpositions.mulEnergy transpositions = 6 := by decide
  have hA : transpositions.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  have he : (transpositions.card : ℝ) ^ 3 / (4 / 3 : ℝ) ≤
      (transpositions.mulEnergy transpositions : ℝ) := by
    rw [hcard, henergy]
    norm_num
  obtain ⟨_, C, _, hC, h⟩ := noncommutativeBalogSzemerediGowers
  obtain ⟨H, hH, ⟨X, hX, hsub, _, hcover⟩, _, g, hg⟩ :=
    h transpositions (4 / 3) hA (by norm_num) he
  have hpos : (0 : ℝ) < (transpositions.card : ℝ) / ((C : ℝ) * (4 / 3 : ℝ) ^ C) := by
    rw [hcard]
    positivity
  have hmeet : ((g • H) ∩ transpositions).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hpos.trans_le hg)
  obtain ⟨a, ha⟩ := hmeet
  obtain ⟨b, hb, _⟩ := Finset.mem_smul_finset.mp (Finset.mem_inter.mp ha).1
  obtain ⟨x, hx, _, _, _⟩ := Finset.mem_mul.mp (hcover (Finset.mul_mem_mul hb hb))
  exact ⟨H, X, hH, hX, ⟨x, hx⟩, hsub, hcover, g, ⟨a, ha⟩⟩

end MathlibExtTest.GraphTheory.NoncommutativeBalogSzemerediGowers
