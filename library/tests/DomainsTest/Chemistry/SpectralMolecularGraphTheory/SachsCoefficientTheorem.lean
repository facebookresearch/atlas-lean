/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.SpectralMolecularGraphTheory.SachsCoefficientTheorem

open WantedExt.Chemistry.SpectralMolecularGraphTheory

-- Bridge test on `K₃` (`n = 3, m = 3, t = 1`).
example :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 3 = 1 ∧
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 2 = 0 ∧
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 1 = -3 ∧
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpoly.coeff 0 = -2 := by
  have h := sachs_coeff_low (⊤ : SimpleGraph (Fin 3))
  have hm := h.2.2.1 (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hm
  rw [show Nat.choose 3 2 = 3 by decide] at hm
  have ht : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 := by decide
  exact ⟨h.1, h.2.1 (by simp), by simpa using hm, by simpa [ht] using h.2.2.2 (by simp)⟩

-- Bridge test on `K₄` (`n = 4, m = 6, t = 4`).
example :
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℤ).charpoly.coeff 2 = -6 ∧
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℤ).charpoly.coeff 1 = -8 := by
  have h := sachs_coeff_low (⊤ : SimpleGraph (Fin 4))
  have hm := h.2.2.1 (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hm
  rw [show Nat.choose 4 2 = 6 by decide] at hm
  have ht : ((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3).card = 4 := by decide
  exact ⟨by simpa using hm, by simpa [ht] using h.2.2.2 (by simp)⟩
