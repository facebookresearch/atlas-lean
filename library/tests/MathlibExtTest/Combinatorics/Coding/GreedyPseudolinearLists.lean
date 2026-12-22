/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.GreedyPseudolinearLists
import Mathlib.Algebra.Field.ZMod

open InformationTheory.GreedyPseudolinear MathlibExt.Combinatorics.Coding Finset

private abbrev F := ZMod 2
private noncomputable def H : Fin 2 → Fin 2 → F := (Pi.basisFun F (Fin 2))
private def orderF := (ZMod.finEquiv 2).toEquiv

-- There really are two ordinary messages. The binary length-six radius-one ball has seven
-- words: 64 · 7² = 3136 < 4096. Uniformly for all 64 centers, the greedy 6×2 matrix must
-- list at most two of the three messages (including zero), charging 24 row evaluations.
example (y : Fin 6 → F) : let A := greedy H 6 1 2 (roster orderF 2)
    (univ.filter fun m ↦ hammingDist y (PseudolinearCodeLists.encode H A.1 m) ≤ 1).card ≤ 2 ∧
      A.2 = 24 := by
  refine ⟨list_bound orderF H 6 1 2 ?_ ?_ y, evaluations orderF H 6 1 2⟩
  · intro s _; exact (Pi.basisFun F (Fin 2)).linearIndependent.comp _ Subtype.val_injective
  · rw [Hamming.card_ball, ZMod.card, Fintype.card_fin, Fintype.card_fin]; decide

-- In a one-position matrix, a successful construction must choose a row that distinguishes
-- the basis columns: choosing the initial all-zero row would fail at center zero.
example : let A := (greedy H 1 0 2 (roster orderF 2)).1
    PseudolinearCodeLists.encode H A (some 0) ≠ PseudolinearCodeLists.encode H A (some 1) := by
  intro A he
  let y := PseudolinearCodeLists.encode H A (some 0)
  have h := ordinary_lists H 1 0 2 (roster orderF 2) (by
    intro a; exact List.mem_ofFn.mpr ⟨finFunctionFinEquiv (fun j ↦ orderF.symm (a j)), by simp⟩)
    (fun s _ ↦ (Pi.basisFun F (Fin 2)).linearIndependent.comp _ Subtype.val_injective)
    (by rw [Hamming.card_ball, ZMod.card, Fintype.card_fin, Fintype.card_fin]; decide) y
  have hall (i : Fin 2) : hammingDist y (PseudolinearCodeLists.encode H A (some i)) = 0 := by
    fin_cases i <;> simp [y, he]
  change (univ.filter fun i ↦
    hammingDist y (PseudolinearCodeLists.encode H A (some i)) ≤ 0).card < 2 at h
  simp [hall] at h

-- An already over-budget prefix contributes nothing even when the suffix length is zero.
example : volume 2 1 0 2 = 0 ∧ volume 2 1 2 1 = 1 := by decide
