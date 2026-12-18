/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ComptonScattering

/-! # Tests for the Compton scattering energy relation -/

open Real InnerProductGeometry WantedExt.Physics

-- At a right angle the conservation laws alone give `E' = E / (1 + E / (m c²))`: the general
-- form needs no hypothesis `0 < E'`.
example {m c E E' : ℝ} (hm : 0 < m) (hc : 0 < c) (hE : 0 < E)
    (e e' pₑ : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (horth : inner ℝ e e' = 0)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    E' = E / (1 + E / (m * c ^ 2)) := by
  have hangle : angle e e' = π / 2 := (inner_eq_zero_iff_angle_eq_pi_div_two e e').1 horth
  simpa using (compton_scattering_energy_of_conservation (h := 0) hm hc hE e e' pₑ he he' hangle
    hEnergy hMomentum).1.1

-- Back-scattering, `e' = -e`, gives `E' = E / (1 + 2 E / (m c²))`.
example {m c h E E' : ℝ} (hm : 0 < m) (hc : 0 < c) (hh : 0 < h) (hE : 0 < E) (hE' : 0 < E')
    (e pₑ : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • (-e) + pₑ) :
    E' = E / (1 + 2 * E / (m * c ^ 2)) := by
  have hne : e ≠ 0 := by
    rintro rfl
    simp at he
  have hangle : angle e (-e) = π := angle_self_neg_of_ne_zero hne
  have := (compton_scattering_energy hm hc hh hE hE' e (-e) pₑ he (by rwa [norm_neg])
    ⟨pi_pos.le, le_rfl⟩ hangle hEnergy hMomentum).1.1
  rw [this]
  ring_nf
  simp only [cos_pi]
  ring

-- Forward scattering without recoil, `e' = e`, `E' = E` and `pₑ = 0`, meets the hypotheses; the
-- recoil energy at a right angle is below the recoil energy of back-scattering.
example {m c E : ℝ} (hm : 0 < m) (hc : 0 < c) (hE : 0 < E) (e : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) :
    E - E / (1 + E / (m * c ^ 2) * (1 - cos (π / 2))) <
      E - E / (1 + E / (m * c ^ 2) * (1 - cos π)) := by
  have hne : e ≠ 0 := by
    rintro rfl
    simp at he
  have hEnergy : E + m * c ^ 2 =
      E + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) := by
    simp [Real.sqrt_sq (by positivity : 0 ≤ m * c ^ 2)]
  exact (compton_scattering_energy_of_conservation (h := 0) hm hc hE e e 0 he he (angle_self hne)
    hEnergy (by simp)).2.2.2.2 ⟨by positivity, by linarith [pi_pos]⟩ ⟨pi_pos.le, le_rfl⟩
    (by linarith [pi_pos])

-- A collision through a right angle: `m = c = E = 1`, `E' = 1 / 2` and `pₑ = e₁ - e₂ / 2` meet
-- the hypotheses of `compton_scattering_energy`.
example : ∃ e e' pₑ : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ ‖e'‖ = 1 ∧ angle e e' = π / 2 ∧
    (1 : ℝ) + 1 * 1 ^ 2 = 1 / 2 + √((1 * 1 ^ 2) ^ 2 + 1 ^ 2 * ‖pₑ‖ ^ 2) ∧
    (1 / 1 : ℝ) • e = (1 / 2 / 1 : ℝ) • e' + pₑ := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1 - (1 / 2 : ℝ) • EuclideanSpace.single 1 1, by simp, by simp, ?_, ?_,
    by simp⟩
  · rw [← inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [EuclideanSpace.inner_single_left]
  · have hp : ‖(EuclideanSpace.single 0 1 - (1 / 2 : ℝ) • EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 5 / 4 := by
      rw [norm_sub_sq_real]
      simp [EuclideanSpace.inner_single_left, norm_smul]
      norm_num
    rw [hp, show ((1 : ℝ) * 1 ^ 2) ^ 2 + 1 ^ 2 * (5 / 4) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
