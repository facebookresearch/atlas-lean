/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CharpolyLowCoeffs

open SimpleGraph

-- Degenerate empty graph on `Fin 0`: `a₀ = 1`.
example : ((⊥ : SimpleGraph (Fin 0)).adjMatrix ℤ).charpoly.coeff 0 = 1 :=
  (⊥ : SimpleGraph (Fin 0)).adjMatrix_charpoly_coeff_low.1

-- Single vertex graph `K₁` (`n = 1`): `a₀ = 1, a₁ = 0`.
example :
    ((⊥ : SimpleGraph (Fin 1)).adjMatrix ℤ).charpoly.coeff 1 = 1 ∧
    ((⊥ : SimpleGraph (Fin 1)).adjMatrix ℤ).charpoly.coeff 0 = 0 := by
  have h := (⊥ : SimpleGraph (Fin 1)).adjMatrix_charpoly_coeff_low
  exact ⟨h.1, h.2.1 (by simp)⟩

-- Complete graph `K₂` (`n = 2, m = 1`): `a₂ = -1`.
example : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ).charpoly.coeff 0 = -1 := by
  have h := (⊤ : SimpleGraph (Fin 2)).adjMatrix_charpoly_coeff_low.2.2.1 (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
  change _ = -((Nat.choose 2 2 : ℕ) : ℤ) at h
  rw [show Nat.choose 2 2 = 1 by decide] at h
  exact h

-- Complete graph `K₃` (`n = 3, m = 3, t = 1`): `a₀ = 1, a₁ = 0, a₂ = -3, a₃ = -2`.
example :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 3 = 1 ∧
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 2 = 0 ∧
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 1 = -3 ∧
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 0 = -2 := by
  have h := (⊤ : SimpleGraph (Fin 3)).adjMatrix_charpoly_coeff_low
  have hm := h.2.2.1 (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hm
  rw [show Nat.choose 3 2 = 3 by decide] at hm
  have ht : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 := by decide
  exact ⟨h.1, h.2.1 (by simp), by simpa using hm, by simpa [ht] using h.2.2.2 (by simp)⟩

-- Cycle graph `C₄` (`n = 4, m = 4, t = 0`): triangle-free so `a₃ = 0`, `a₂ = -4`.
example :
    let C4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j =>
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
    (C4.adjMatrix ℤ).charpoly.coeff 2 = -4 ∧
    (C4.adjMatrix ℤ).charpoly.coeff 1 = 0 := by
  intro C4
  have h := C4.adjMatrix_charpoly_coeff_low
  have hm : C4.edgeFinset.card = 4 := by decide
  have ht : (C4.cliqueFinset 3).card = 0 := by decide
  exact ⟨by simpa [hm] using h.2.2.1 (by simp), by simpa [ht] using h.2.2.2 (by simp)⟩

-- Complete graph `K₄` (`n = 4, m = 6, t = 4`): `a₂ = -6, a₃ = -8`.
example :
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℤ).charpoly.coeff 2 = -6 ∧
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℤ).charpoly.coeff 1 = -8 := by
  have h := (⊤ : SimpleGraph (Fin 4)).adjMatrix_charpoly_coeff_low
  have hm := h.2.2.1 (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hm
  rw [show Nat.choose 4 2 = 6 by decide] at hm
  have ht : ((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3).card = 4 := by decide
  exact ⟨by simpa using hm, by simpa [ht] using h.2.2.2 (by simp)⟩
