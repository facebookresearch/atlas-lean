/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LeakyVaccineExistsUniqueSolution
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for existence and uniqueness in the leaky-vaccine model
-/

namespace DomainsTest.Biology.Epidemiology.LeakyVaccineExistsUniqueSolution

open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
open WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted

-- From a single susceptible individual the vaccinated coordinate starts at zero with
-- derivative three. The same trajectory stays in the population bounds at all forward times.
example : ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 (.inr 1) = 0 ∧
    HasDerivAt (fun t => x t (.inr 1)) 3 0 ∧
    ∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ totalPopulation (x t) ≤ 40 := by
  let z : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim 0 ![1, 0, 0, 0]
  have hn : ∀ i, 0 ≤ z i := by
    rintro (i | i) <;> fin_cases i <;> norm_num [z]
  have hN : totalPopulation z = 1 := by
    norm_num [totalPopulation, z, Fintype.sum_sum_type, Fin.sum_univ_four]
  obtain ⟨x, h₀, hd, hb, -⟩ := exists_unique_solution bistableParams_valid hn
    (by rw [hN]; norm_num) (by norm_num [hN, bistableParams])
  refine ⟨x, by rw [h₀]; rfl, ?_, fun t ht => ⟨(hb t ht).1, ?_⟩⟩
  · have h := hasDerivAt_pi.mp (hd 0 le_rfl) (.inr 1)
    rw [h₀] at h
    simpa [field, z, bistableParams] using h
  · calc totalPopulation (x t) ≤ _ := (hb t ht).2
         _ = 40 := by norm_num [bistableParams]

-- At the population ceiling the constant disease-free curve is the unique forward solution,
-- even when no nonnegativity or population bound is assumed of the competing curve.
example {P : Params} (hP : P.Valid) {y : ℝ → Fin 4 ⊕ Fin 4 → ℝ} (hy₀ : y 0 = dfe P)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (field P (y t)) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = dfe P := by
  have hn : ∀ i, 0 ≤ dfe P i := by
    rintro (i | i)
    · simp [dfe]
    · fin_cases i <;> simp [dfe] <;> positivity [hP.Λ_pos, hP.μ_pos, hP.σ_nonneg]
  have hN := totalPopulation_dfe hP
  obtain ⟨_, _, _, _, hu⟩ := exists_unique_solution hP hn
    (hN ▸ div_pos hP.Λ_pos hP.μ_pos) hN.le
  have hc (s : ℝ) : HasDerivAt (fun _ : ℝ => dfe P) (field P (dfe P)) s := by
    rw [field_dfe hP]
    exact hasDerivAt_const s _
  exact (hu y hy₀ hy t ht).trans (hu (fun _ => dfe P) rfl (fun s _ => hc s) t ht).symm

end DomainsTest.Biology.Epidemiology.LeakyVaccineExistsUniqueSolution
