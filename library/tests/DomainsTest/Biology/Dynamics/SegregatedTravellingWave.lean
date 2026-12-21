/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SegregatedTravellingWave
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-! # Three-phenotype travelling-wave consequences -/

open Filter MeasureTheory Set Topology
open WantedExt.Biology.SegregatedTravellingWaveWanted

private def weight : Fin 3 → ℝ := fun i => i.val + 1
private def mobility : Fin 3 → ℝ := fun i => i.val + 2
private def growth : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
private def mass : Fin 3 → ℝ := fun i => i.val

section

variable {c : ℝ} {z : Fin 3 → ℝ} {n : Fin 3 → ℝ → ℝ} {p : ℝ → ℝ}
variable (h : IsSegregatedTravellingWave 1 weight mobility growth mass
  (fun q => 1 - q) 1 c z n p)

example : 0 < c ∧ z 0 = 0 ∧ z 0 < z 1 ∧ z 1 < z 2 :=
  ⟨h.speed_pos, h.interface_zero, h.interfaces_ordered (by decide),
    h.interfaces_ordered (by decide)⟩

example (x : ℝ) (hx : x < 0) : 0 < n 0 x ∧ n 1 x = 0 := by
  constructor
  · apply h.density_pos
    simpa [waveBand, h.interface_zero] using hx
  · apply h.density_zero
    simp [waveBand, h.interface_zero, hx.not_gt]

example (x : ℝ) (hx : z 1 < x) (hx' : x < z 2) :
    0 < n 2 x ∧ n 0 x = 0 ∧ 0 ≤ n 1 x := by
  have hpred : (2 : Fin 3) - 1 = 1 := by decide
  have h01 : z 0 < z 1 := h.interfaces_ordered (by decide)
  refine ⟨h.density_pos 2 x ?_, h.density_zero 0 x ?_, h.density_nonneg 1 x⟩
  · simpa [waveBand, hpred] using (show x ∈ Ioo (z 1) (z 2) from ⟨hx, hx'⟩)
  · simpa [waveBand] using (h01.trans hx).not_gt

example : ContinuousOn (n 1) (Ioo 0 (z 1)) ∧ StrictAntiOn (n 1) (Ioo 0 (z 1)) ∧
    IntegrableOn (n 1) (Ioo 0 (z 1)) ∧ (∫ x in Ioo 0 (z 1), n 1 x) = 1 := by
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have hband : waveBand 1 z 1 = Ioo 0 (z 1) := by
    simp [waveBand, h.interface_zero, h1]
  rw [← hband]
  exact ⟨h.density_continuous 1, h.density_decreasing 1, h.mass_integrable 1 h1,
    by simpa [mass] using h.mass_eq 1 h1⟩

example : (∀ᵐ x ∂volume, p x = ∑ i, weight i * n i x) ∧
    Tendsto p atBot (𝓝 1) ∧ Continuous p :=
  ⟨h.pressure_eq, h.pressure_rear, h.pressure_continuous⟩

example : 0 < p (z 1) ∧ p (z 1) < p 0 ∧ p (z 2) = 0 := by
  have h12 : z 1 < z (Fin.last 2) := h.interfaces_ordered (by decide)
  have h01 : 0 < z 1 := h.interface_zero ▸ h.interfaces_ordered (show (0 : Fin 3) < 1 by decide)
  exact ⟨h.pressure_pos _ h12, h.pressure_decreasing (h01.trans h12) h12 h01,
    h.pressure_zero _ le_rfl⟩

example : ContDiffOn ℝ 2 p (Ioo (z 1) (z 2)) := by
  have h21 : (2 : Fin 3) - 1 = 1 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  simpa [waveBand, h21, h2] using h.pressure_smooth 2

example : p 0 = Real.sqrt (2 * c * ∑ j ∈ Finset.univ.erase 0,
    weight j * mass j / mobility j) :=
  h.pressure_at_zero

example : HasDerivWithinAt p (-c / 2) (Iic 0) 0 ∧
    HasDerivWithinAt p (-c / 3) (Ici 0) 0 ∧
    HasDerivWithinAt p (-c / 3) (Iic (z 1)) (z 1) ∧
    HasDerivWithinAt p (-c / 4) (Ici (z 1)) (z 1) := by
  have h01 := h.interface_slopes 0 1 (by decide)
  have h12 := h.interface_slopes 1 2 (by decide)
  norm_num [mobility, h.interface_zero] at h01 h12
  exact ⟨h01.1, h01.2, h12.1, h12.2⟩

example (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => (c * n 1 x + mobility 1 * n 1 x * deriv p x) * deriv φ x) ∧
      (∫ x, (c * n 1 x + mobility 1 * n 1 x * deriv p x) * deriv φ x) = 0 := by
  have hw := h.wave_equation 1 φ hφ hs
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  exact ⟨hw.1, by simpa [growth, h1] using hw.2.2⟩

example (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => (1 - p x) * n 0 x * φ x) ∧
      (∫ x, (c * n 0 x + mobility 0 * n 0 x * deriv p x) * deriv φ x) =
        ∫ x, (1 - p x) * n 0 x * φ x := by
  have hw := h.wave_equation 0 φ hφ hs
  exact ⟨by simpa [growth] using hw.2.1, by simpa [growth] using hw.2.2⟩

end

private lemma three_phenotype_wave :
    ∃ c z n p, IsSegregatedTravellingWave 1 weight mobility growth mass
      (fun q => 1 - q) 1 c z n p := by
  refine exists_segregatedTravellingWave 1 weight mobility growth (fun q => 1 - q) 1
    (fun i => by dsimp [weight]; positivity) (fun i => by dsimp [mobility]; positivity)
    ?_ (by norm_num) (by norm_num) ?_ (by norm_num [growth])
    (fun i hi => by simp [growth, hi]) mass ?_
  · intro i j h
    have hv : i.val < j.val := h
    have hR : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hv
    exact add_lt_add_of_lt_of_le hR le_rfl
  · intro q _
    refine ⟨-1, ?_, by norm_num⟩
    exact (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id q)).hasDerivWithinAt
  · intro i hi
    change (0 : ℝ) < (i.val : ℝ)
    exact_mod_cast (show 0 < i.val from Fin.pos_iff_ne_zero.mpr hi)

/-- Both passive masses remain prescribed when the middle interface connects distinct slopes. -/
example :
    ∃ c : ℝ, ∃ z : Fin 3 → ℝ, ∃ n : Fin 3 → ℝ → ℝ, ∃ p : ℝ → ℝ,
      0 < c ∧ z 0 = 0 ∧ z 0 < z 1 ∧ z 1 < z 2 ∧
      (∫ x in Ioo 0 (z 1), n 1 x) = 1 ∧
      (∫ x in Ioo (z 1) (z 2), n 2 x) = 2 ∧
      HasDerivWithinAt p (-c / 3) (Iic (z 1)) (z 1) ∧
      HasDerivWithinAt p (-c / 4) (Ici (z 1)) (z 1) := by
  obtain ⟨c, z, n, p, h⟩ := three_phenotype_wave
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) - 1 = 1 := by decide
  have hs := h.interface_slopes 1 2 (by decide)
  norm_num [mobility] at hs
  have hm₁ : (∫ x in Ioo 0 (z 1), n 1 x) = 1 := by
    simpa [waveBand, h1, h.interface_zero, mass] using h.mass_eq 1 h1
  have hm₂ : (∫ x in Ioo (z 1) (z 2), n 2 x) = 2 := by
    simpa [waveBand, h2, h21, mass] using h.mass_eq 2 h2
  exact ⟨c, z, n, p, h.speed_pos, h.interface_zero, h.interfaces_ordered (by decide),
    h.interfaces_ordered (by decide), hm₁, hm₂, hs.1, hs.2⟩
