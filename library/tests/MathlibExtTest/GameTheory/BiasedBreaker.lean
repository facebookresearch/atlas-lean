/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BiasedBreaker
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.BiasedBreaker

-- Maker takes one site; Breaker answers with two. The triple and the disjoint pair have
-- total potential 1/27 + 1/9, strictly below 1/3. The reply works against every play.
private def targets : Finset (Finset (Fin 5)) := {{0,1,2}, {3,4}}
example : ∃ R : Finset (Fin 5) → Finset (Fin 5) → Finset (Fin 5),
    (∀ M B, R M B ⊆ univ \ (M ∪ B) ∧ (R M B).card = min 2 (univ \ (M ∪ B)).card) ∧
    ∀ M B, AfterMaker univ 1 R M B → ∀ e ∈ targets, ¬e ⊆ M := by
  apply exists_winning_reply _ _ _ _ (by decide) (by decide)
  have e : ({0,1,2} : Finset (Fin 5)) ≠ {3,4} := by decide
  have h₁ : ({0,1,2} : Finset (Fin 5)).card = 3 := by decide
  have h₂ : ({3,4} : Finset (Fin 5)).card = 2 := by decide
  norm_num [targets,e,h₁,h₂]

-- Both biases exceed one. The board is exhausted in the first short Breaker turn;
-- the root is the positive square root of four, and the target has three sites.
example : ∃ R : Finset (Fin 4) → Finset (Fin 4) → Finset (Fin 4),
    (∀ M B, R M B ⊆ univ \ (M ∪ B) ∧ (R M B).card = min 3 (univ \ (M ∪ B)).card) ∧
    ∀ M B, AfterMaker univ 2 R M B → ¬({0,1,3} : Finset (Fin 4)) ⊆ M := by
  have hn : ((4 : ℝ) ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = 4 := by
    simpa using (Real.rpow_inv_natCast_pow (x := 4) (n := 2) (by norm_num) (by decide))
  have root : (4 : ℝ) ^ (2 : ℝ)⁻¹ = 2 := by nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) (2:ℝ)⁻¹]
  obtain ⟨R,hR,safe⟩ := exists_winning_reply (univ : Finset (Fin 4)) {{0,1,3}} 2 3
    (by decide) (by decide) (by
      have c : ({0,1,3} : Finset (Fin 4)).card = 3 := by decide
      norm_num [c,root])
  exact ⟨R,hR,fun M B h => safe M B h _ (mem_singleton_self _)⟩

-- At equality, a one-element target can be completed by Maker's opening move.
example (R : Finset (Fin 1) → Finset (Fin 1) → Finset (Fin 1)) :
    AfterMaker univ 1 R {0} ∅ ∧ ({0} : Finset (Fin 1)) ⊆ {0} := by
  exact ⟨.first _ (subset_univ _) (by decide), subset_rfl⟩
