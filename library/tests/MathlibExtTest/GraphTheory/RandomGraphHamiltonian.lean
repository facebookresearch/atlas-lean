/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RandomGraphHamiltonian
import Mathlib.Tactic.NormNum

/-!
# Tests for Hamiltonicity at fixed edge count

Check the impossible-edge-count convention, the one-vertex exception and the eventual
quantifiers in the limit theorem.
-/

open Filter SimpleGraph MathlibExt.GraphTheory.RandomGraphHamiltonianErdosProblem746Wanted

example {n m : ℕ} (h : n.choose 2 < m) : hamiltonianProportion n m = 0 := by
  classical
  have hne (G : SimpleGraph (Fin n)) : G.edgeFinset.card ≠ m := by
    have hle := Finset.card_le_card (edgeFinset_mono (show G ≤ ⊤ from le_top))
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hle
    exact (hle.trans_lt h).ne
  simp [hamiltonianProportion, hne]

example : hamiltonianProportion 1 0 = 1 := by
  classical
  have hw (G : SimpleGraph (Fin 1)) : G.IsHamiltonian := IsHamiltonian.of_card_eq_one (by simp)
  have hpos : 0 < (Finset.univ.filter fun G : SimpleGraph (Fin 1) => G.edgeFinset.card = 0).card :=
    Finset.card_pos.mpr ⟨⊥, by simp⟩
  simp only [hamiltonianProportion, hw, and_true]
  exact div_self (by exact_mod_cast hpos.ne')

example (M : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.log n ≤ M n ∧ M n ≤ n.choose 2) :
    ∀ᶠ n in atTop, (9 / 10 : ℝ) < hamiltonianProportion n (M n) := by
  have ht := randomGraphManyEdgesHamiltonian_holds (1 / 2) (by norm_num) M (by
    simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] using h)
  exact ht.eventually (lt_mem_nhds (by norm_num))
