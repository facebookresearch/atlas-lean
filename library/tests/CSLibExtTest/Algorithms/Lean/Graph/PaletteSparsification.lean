/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.PaletteSparsification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for sampled palettes, conflict graphs and their encodings -/

namespace CSLibExtTest.PaletteSparsification

open MathlibExt.ComputerScience.PaletteSparsificationWanted
open MetaMathlibExt.Complexity.NPComplete.ListColoring
open scoped ENNReal

-- On two adjacent vertices choose one of two colors and two of three colors. Each
-- legal joint outcome has mass 1/6. Duplicating a color is not sampling without replacement.
private def palettes : Fin 2 → Finset ℕ := ![{0, 1}, {0, 1, 2}]
private def sizes : Fin 2 → ℕ := ![1, 2]
private def legal : Fin 2 → Finset ℕ := ![{0}, {1, 2}]
private def short : Fin 2 → Finset ℕ := ![{0}, {1}]

example : ∃ μ : PMF (Fin 2 → Finset ℕ), μ legal = (6 : ℝ≥0∞)⁻¹ ∧ μ short = 0 := by
  obtain ⟨μ, mass, _⟩ := paletteSparsification 2 ⊤ palettes sizes
  refine ⟨μ, ?_, ?_⟩ <;> rw [mass, Fin.prod_univ_two] <;>
    norm_num [legal, short, palettes, sizes, Finset.mem_powersetCard, Nat.choose]
  rw [← ENNReal.mul_inv (by norm_num : (2 : ℝ≥0∞) ≠ 0 ∨ (3 : ℝ≥0∞) ≠ ⊤) (by norm_num)]
  norm_num

-- All colors are forced when the requested size exceeds the palette size. This also
-- handles an empty palette with a positive request and a nonempty palette with a zero request.
private def clipped : Fin 3 → Finset ℕ := ![{4, 7}, ∅, {9}]
private def request : Fin 3 → ℕ := ![10, 1, 0]
private def onlyLists : Fin 3 → Finset ℕ := ![{4, 7}, ∅, ∅]

example : ∃ μ : PMF (Fin 3 → Finset ℕ), μ onlyLists = 1 ∧
    ∀ L ∈ μ.support, L = onlyLists := by
  obtain ⟨μ, mass, supp, _⟩ := paletteSparsification 3 ⊥ clipped request
  refine ⟨μ, ?_, ?_⟩
  · rw [mass, Fin.prod_univ_three]
    norm_num [clipped, request, onlyLists, Finset.mem_powersetCard, Nat.choose]
  · intro L hL; funext v; have p := supp L hL v
    fin_cases v
    · apply Finset.eq_of_subset_of_card_le p.1; rw [p.2]; decide
    · exact Finset.subset_empty.mp p.1
    · exact Finset.card_eq_zero.mp (by simpa [request] using p.2)

-- An edge between disjoint singleton lists disappears, but one shared singleton on
-- both ends makes both the original and the conflict instance infeasible.
private def pair (common : Bool) : Fin 2 → Finset ℕ := ![{0}, {if common then 0 else 1}]

example : conflictGraph 2 ⊤ (pair false) = ⊥ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conflictGraph, pair]

example (c : Bool) : listColoringDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (listInstance 2 (conflictGraph 2 ⊤ (pair c)) (pair c))) = !c := by
  cases c
  · apply (listColoringDec_encode_iff ..).mpr
    refine ⟨Fin.val, (isListColoring_conflict_iff ..).mp ⟨?_, ?_⟩⟩
    · intro v; fin_cases v <;> simp [pair]
    · intro u v adj; exact Fin.val_ne_of_ne adj.ne
  · apply Bool.eq_false_iff.mpr
    intro yes; obtain ⟨χ, ok⟩ := (listColoringDec_encode_iff ..).mp yes
    obtain ⟨lists, proper⟩ := (isListColoring_conflict_iff ..).mpr ok
    have h0 : χ 0 = 0 := by simpa [pair] using lists 0
    have h1 : χ 1 = 0 := by simpa [pair] using lists 1
    exact proper 0 1 (by decide) (h0.trans h1.symm)

end CSLibExtTest.PaletteSparsification
