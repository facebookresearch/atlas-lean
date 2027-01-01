/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Design.BlockDesign
import Mathlib.Data.Fin.VecNotation

/-! # Tests for balanced incomplete block designs -/

namespace MathlibExtTest.BlockDesign

open Combinatorics Finset

-- Each pair occurs twice, at distinct indices.
private def doubled : Fin 6 → Finset (Fin 3) :=
  ![{0, 1}, {0, 1}, {0, 2}, {0, 2}, {1, 2}, {1, 2}]

private theorem doubled_design : IsBlockDesign doubled 2 2 := by
  constructor <;> decide

example (x : Fin 3) : #{i | x ∈ doubled i} = 4 := by
  obtain ⟨r, hr, hb, -⟩ := doubled_design.parameter_relations
  rw [hr]
  omega

example : ¬ IsBlockDesign doubled 2 1 := by
  intro h
  have he := h.pair_card 0 1 (by decide)
  rw [doubled_design.pair_card 0 1 (by decide)] at he
  contradiction

-- The empty family covers every pair zero times, but is not a design.
example (B : Fin 0 → Finset (Fin 3)) : ¬ IsBlockDesign B 2 0 := fun h ↦ (lt_irrefl 0) h.pos

example (B : Fin 3 → Finset (Fin 4)) : ¬ IsBlockDesign B 2 1 :=
  fun h ↦ (by decide : ¬ 4 ≤ 3) h.fisher_inequality

-- The four complements of singletons form a symmetric design of multiplicity two.
private def triples (i : Fin 4) : Finset (Fin 4) := univ.erase i

private theorem triples_design : IsBlockDesign triples 3 2 := by
  constructor <;> decide

example (i j : Fin 4) (hij : i ≠ j) : (triples i ∩ triples j).card = 2 :=
  triples_design.card_inter_of_symmetric hij

-- The parameters satisfy 7 · 6 = 2 · 21, but 7 - 2 is not a square.
example (B : Fin 22 → Finset (Fin 22)) : ¬ IsBlockDesign B 7 2 := by
  intro h
  obtain ⟨m, hm⟩ := h.schutzenberger ⟨11, rfl⟩
  rcases Nat.lt_or_ge m 3 with hlt | hge
  · have hle : m ≤ 2 := by omega
    have := Nat.mul_le_mul hle hle
    omega
  · have := Nat.mul_le_mul hge hge
    omega

end MathlibExtTest.BlockDesign
