/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Uncertainty estimate of the hydrogen ground state

For positive `ℏ`, `m` and `κ`, the trial energy `E a = ℏ ^ 2 / (2 * m * a ^ 2) - κ / a`
on `a > 0` is strictly decreasing on `(0, a₀]` and strictly increasing on `[a₀, ∞)`,
where `a₀ = ℏ ^ 2 / (m * κ)` is the Bohr radius. It attains its global minimum over
positive radii at `a₀` with value `-(m * κ ^ 2) / (2 * ℏ ^ 2)`, tends to `+∞` as
`a → 0⁺` and to zero from below as `a → +∞`.

Source: N. Walet, *Quantum Mechanics*, Section 12.1, "The Uncertainty Principle",
[LibreTexts edition](https://phys.libretexts.org/Bookshelves/Quantum_Mechanics/Quantum_Mechanics_%28Walet%29/12%3A_Quantum_Mechanics_of_the_Hydrogen_Atom/12.01%3A_The_Uncertainty_Principle).
Further reading: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, Chapter 38, [online edition](https://www.feynmanlectures.caltech.edu/I_38.html).
-/

open Set Filter Topology

namespace MathlibExt.Physics

/-- Energy differences factor through `(y - x)` times a symmetric factor. -/
private theorem energy_sub_diff {ℏ m κ x y : ℝ} (hm : 0 < m) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    (ℏ ^ 2 / (2 * m * x ^ 2) - κ / x) - (ℏ ^ 2 / (2 * m * y ^ 2) - κ / y)
      = (y - x) * ((ℏ ^ 2 / (2 * m)) * (x + y) - κ * x * y) / (x ^ 2 * y ^ 2) := by
  have hm' : m ≠ 0 := ne_of_gt hm
  field_simp [hx, hy]
  ring

/-- The Bohr radius `a₀ = ℏ ^ 2 / (m * κ)` satisfies `κ * a₀ = 2 * C`
with `C = ℏ ^ 2 / (2 * m)`. -/
private theorem kappa_mul_bohr {ℏ m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    κ * (ℏ ^ 2 / (m * κ)) = 2 * (ℏ ^ 2 / (2 * m)) := by
  have hm' : m ≠ 0 := ne_of_gt hm
  have hκ' : κ ≠ 0 := ne_of_gt hκ
  field_simp

/-- Excess energy over the minimum is a nonnegative square fraction. -/
private theorem energy_sub_min {ℏ m κ x : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hκ : 0 < κ)
    (hx : x ≠ 0) :
    (ℏ ^ 2 / (2 * m * x ^ 2) - κ / x)
        - (ℏ ^ 2 / (2 * m * (ℏ ^ 2 / (m * κ)) ^ 2) - κ / (ℏ ^ 2 / (m * κ)))
      = (ℏ ^ 2 / (2 * m)) * (x - ℏ ^ 2 / (m * κ)) ^ 2
        / (x ^ 2 * (ℏ ^ 2 / (m * κ)) ^ 2) := by
  have hℏ' : ℏ ≠ 0 := ne_of_gt hℏ
  have hm' : m ≠ 0 := ne_of_gt hm
  have hκ' : κ ≠ 0 := ne_of_gt hκ
  have ha₀ : ℏ ^ 2 / (m * κ) ≠ 0 :=
    div_ne_zero (pow_pos hℏ 2).ne' (mul_ne_zero hm' hκ')
  field_simp [hx]
  ring

/-- The trial energy is strictly decreasing on `(0, a₀]`. -/
private theorem strictAntiOn_Ioc {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hκ : 0 < κ) :
    StrictAntiOn (fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a)
      (Ioc 0 (ℏ ^ 2 / (m * κ))) := by
  intro x hx y hy hxy
  rw [mem_Ioc] at hx hy
  obtain ⟨hx0, -⟩ := hx
  obtain ⟨hy0, hya⟩ := hy
  have hC : 0 < ℏ ^ 2 / (2 * m) := div_pos (pow_pos hℏ 2) (mul_pos (by norm_num) hm)
  have hka : κ * (ℏ ^ 2 / (m * κ)) = 2 * (ℏ ^ 2 / (2 * m)) := kappa_mul_bohr hm hκ
  have h1 : κ * y ≤ 2 * (ℏ ^ 2 / (2 * m)) := by
    have h := mul_le_mul_of_nonneg_left hya hκ.le
    rwa [hka] at h
  have h2 : κ * x * y ≤ 2 * (ℏ ^ 2 / (2 * m)) * x := by
    have h := mul_le_mul_of_nonneg_right h1 hx0.le
    linarith [h]
  have h3 : 0 < (ℏ ^ 2 / (2 * m)) * (y - x) := mul_pos hC (sub_pos.mpr hxy)
  have hfac : 0 < (ℏ ^ 2 / (2 * m)) * (x + y) - κ * x * y := by linarith [h2, h3]
  have hden : 0 < x ^ 2 * y ^ 2 := mul_pos (pow_pos hx0 2) (pow_pos hy0 2)
  have hpos : 0 < (ℏ ^ 2 / (2 * m * x ^ 2) - κ / x)
      - (ℏ ^ 2 / (2 * m * y ^ 2) - κ / y) := by
    rw [energy_sub_diff (x := x) (y := y) hm (ne_of_gt hx0) (ne_of_gt hy0)]
    exact div_pos (mul_pos (sub_pos.mpr hxy) hfac) hden
  have hlt : ℏ ^ 2 / (2 * m * y ^ 2) - κ / y
      < ℏ ^ 2 / (2 * m * x ^ 2) - κ / x := by
    linarith [hpos]
  exact hlt

/-- The trial energy is strictly increasing on `[a₀, ∞)`. -/
private theorem strictMonoOn_Ici {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hκ : 0 < κ) :
    StrictMonoOn (fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a)
      (Ici (ℏ ^ 2 / (m * κ))) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  have ha₀ : 0 < ℏ ^ 2 / (m * κ) := div_pos (pow_pos hℏ 2) (mul_pos hm hκ)
  have hx0 : 0 < x := lt_of_lt_of_le ha₀ hx
  have hy0 : 0 < y := lt_trans hx0 hxy
  have hC : 0 < ℏ ^ 2 / (2 * m) := div_pos (pow_pos hℏ 2) (mul_pos (by norm_num) hm)
  have hka : κ * (ℏ ^ 2 / (m * κ)) = 2 * (ℏ ^ 2 / (2 * m)) := kappa_mul_bohr hm hκ
  have h1 : 2 * (ℏ ^ 2 / (2 * m)) ≤ κ * x := by
    have h := mul_le_mul_of_nonneg_left hx hκ.le
    rwa [hka] at h
  have h2 : 2 * (ℏ ^ 2 / (2 * m)) * y ≤ κ * x * y := by
    have h := mul_le_mul_of_nonneg_right h1 hy0.le
    linarith [h]
  have h3 : (ℏ ^ 2 / (2 * m)) * (x - y) < 0 :=
    mul_neg_of_pos_of_neg hC (sub_neg.mpr hxy)
  have hfac : (ℏ ^ 2 / (2 * m)) * (x + y) - κ * x * y < 0 := by linarith [h2, h3]
  have hden : 0 < x ^ 2 * y ^ 2 := mul_pos (pow_pos hx0 2) (pow_pos hy0 2)
  have hneg : (ℏ ^ 2 / (2 * m * x ^ 2) - κ / x)
      - (ℏ ^ 2 / (2 * m * y ^ 2) - κ / y) < 0 := by
    rw [energy_sub_diff (x := x) (y := y) hm (ne_of_gt hx0) (ne_of_gt hy0)]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hfac) hden
  have hlt : ℏ ^ 2 / (2 * m * x ^ 2) - κ / x
      < ℏ ^ 2 / (2 * m * y ^ 2) - κ / y := by
    linarith [hneg]
  exact hlt

/-- The trial energy attains its global minimum over positive radii at `a₀`. -/
private theorem isMinOn_Ioi {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hκ : 0 < κ) :
    IsMinOn (fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a) (Ioi 0)
      (ℏ ^ 2 / (m * κ)) := by
  rw [isMinOn_iff]
  intro x hx
  rw [mem_Ioi] at hx
  have ha₀ : 0 < ℏ ^ 2 / (m * κ) := div_pos (pow_pos hℏ 2) (mul_pos hm hκ)
  have hC : 0 < ℏ ^ 2 / (2 * m) := div_pos (pow_pos hℏ 2) (mul_pos (by norm_num) hm)
  have hnonneg : 0 ≤ (ℏ ^ 2 / (2 * m * x ^ 2) - κ / x)
      - (ℏ ^ 2 / (2 * m * (ℏ ^ 2 / (m * κ)) ^ 2) - κ / (ℏ ^ 2 / (m * κ))) := by
    rw [energy_sub_min (x := x) hℏ hm hκ (ne_of_gt hx)]
    exact div_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (mul_pos (pow_pos hx 2) (pow_pos ha₀ 2)).le
  have hle : ℏ ^ 2 / (2 * m * (ℏ ^ 2 / (m * κ)) ^ 2) - κ / (ℏ ^ 2 / (m * κ))
      ≤ ℏ ^ 2 / (2 * m * x ^ 2) - κ / x := by
    linarith [hnonneg]
  exact hle

/-- The minimum value is `-(m * κ ^ 2) / (2 * ℏ ^ 2)`. -/
private theorem energy_at_bohr {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hκ : 0 < κ) :
    ℏ ^ 2 / (2 * m * (ℏ ^ 2 / (m * κ)) ^ 2) - κ / (ℏ ^ 2 / (m * κ))
      = -(m * κ ^ 2) / (2 * ℏ ^ 2) := by
  have hℏ' : ℏ ≠ 0 := ne_of_gt hℏ
  have hm' : m ≠ 0 := ne_of_gt hm
  have hκ' : κ ≠ 0 := ne_of_gt hκ
  have ha₀ : ℏ ^ 2 / (m * κ) ≠ 0 :=
    div_ne_zero (pow_pos hℏ 2).ne' (mul_ne_zero hm' hκ')
  field_simp
  ring

/-- The trial energy tends to `+∞` as `a → 0⁺`. -/
private theorem tendsto_nhdsGT {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) :
    Tendsto (fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a) (𝓝[>] 0) atTop := by
  have hC : 0 < ℏ ^ 2 / (2 * m) := div_pos (pow_pos hℏ 2) (mul_pos (by norm_num) hm)
  have hsub : Tendsto (fun a : ℝ => ℏ ^ 2 / (2 * m) - κ * a) (𝓝[>] 0)
      (𝓝 (ℏ ^ 2 / (2 * m))) := by
    have hcont : ContinuousAt (fun a : ℝ => ℏ ^ 2 / (2 * m) - κ * a) 0 := by
      fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hbase : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuousWithinAt_id
      simpa using hbase.pow 2
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mem_Ioi.mpr (pow_pos ha 2)
  have hinv : Tendsto (fun a : ℝ => (a ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hmul := Filter.Tendsto.pos_mul_atTop hC hsub hinv
  have heq : (fun a : ℝ => (ℏ ^ 2 / (2 * m) - κ * a) * (a ^ 2)⁻¹)
      =ᶠ[𝓝[>] 0] (fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hm' : m ≠ 0 := ne_of_gt hm
    field_simp
  exact Tendsto.congr' heq hmul

/-- The trial energy tends to zero from below as `a → +∞`. -/
private theorem tendsto_atTop_nhdsLT {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hκ : 0 < κ) :
    Tendsto (fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a) atTop (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hsq : Tendsto (fun a : ℝ => (a ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    have h1 : Tendsto (fun a : ℝ => (ℏ ^ 2 / (2 * m)) * (a ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hsq
    have h2 : Tendsto (fun a : ℝ => κ * a⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul κ
    have hsub := h1.sub h2
    have heq : (fun a : ℝ => (ℏ ^ 2 / (2 * m)) * (a ^ 2)⁻¹ - κ * a⁻¹)
        =ᶠ[atTop] (fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a) := by
      filter_upwards [eventually_ne_atTop 0] with a ha
      have hm' : m ≠ 0 := ne_of_gt hm
      field_simp [ha]
    simpa using Tendsto.congr' heq hsub
  · have hev : ∀ᶠ a : ℝ in atTop, ℏ ^ 2 / (2 * m * a ^ 2) - κ / a < 0 := by
      filter_upwards [eventually_gt_atTop ((ℏ ^ 2 / (2 * m)) / κ),
        eventually_ne_atTop 0] with a hagt hane
      have hC : 0 < ℏ ^ 2 / (2 * m) :=
        div_pos (pow_pos hℏ 2) (mul_pos (by norm_num) hm)
      have hκ' : κ ≠ 0 := ne_of_gt hκ
      have hm' : m ≠ 0 := ne_of_gt hm
      have hκC : κ * ((ℏ ^ 2 / (2 * m)) / κ) = ℏ ^ 2 / (2 * m) := by
        field_simp
      have hlt : ℏ ^ 2 / (2 * m) < κ * a := by
        have h := mul_lt_mul_of_pos_left hagt hκ
        rwa [hκC] at h
      have hpos : 0 < a := lt_trans (div_pos hC hκ) hagt
      have hEq : ℏ ^ 2 / (2 * m * a ^ 2) - κ / a
          = ((ℏ ^ 2 / (2 * m)) - κ * a) / a ^ 2 := by
        field_simp [hane]
      rw [hEq]
      apply div_neg_of_neg_of_pos _ (pow_pos hpos 2)
      linarith [hlt]
    exact hev.mono fun a ha => mem_Iio.mpr ha

/-- For `ℏ, m, κ > 0`, estimate the kinetic energy of an electron confined to radius `a > 0`
by `ℏ ^ 2 / (2 * m * a ^ 2)`. The resulting trial energy
`E a = ℏ ^ 2 / (2 * m * a ^ 2) - κ / a` is strictly decreasing on `(0, a₀]` and strictly
increasing on `[a₀, ∞)`, where `a₀ = ℏ ^ 2 / (m * κ) > 0`. It attains its global minimum
over positive radii at `a₀`, with value `-m * κ ^ 2 / (2 * ℏ ^ 2)`. The energy tends to
`+∞` as `a → 0⁺` and to zero from below as `a → +∞`.

For the Coulomb interaction, `κ = e² / (4π ε₀)`. This is the nonrelativistic estimate with
a fixed point proton; its prefactor depends on the chosen kinetic-energy estimate.

Source: N. Walet, *Quantum Mechanics*, Section 12.1, "The Uncertainty Principle",
[LibreTexts edition](https://phys.libretexts.org/Bookshelves/Quantum_Mechanics/Quantum_Mechanics_%28Walet%29/12%3A_Quantum_Mechanics_of_the_Hydrogen_Atom/12.01%3A_The_Uncertainty_Principle).
Further reading: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, Chapter 38, [online edition](https://www.feynmanlectures.caltech.edu/I_38.html). -/
public theorem hydrogen_ground_state_uncertainty_estimate
    {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hκ : 0 < κ) :
    let E : ℝ → ℝ := fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a
    let a₀ : ℝ := ℏ ^ 2 / (m * κ)
    0 < a₀ ∧
    StrictAntiOn E (Ioc 0 a₀) ∧
    StrictMonoOn E (Ici a₀) ∧
    IsMinOn E (Ioi 0) a₀ ∧
    E a₀ = -(m * κ ^ 2) / (2 * ℏ ^ 2) ∧
    Tendsto E (𝓝[>] 0) atTop ∧
    Tendsto E atTop (𝓝[<] 0)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (pow_pos hℏ 2) (mul_pos hm hκ)
  · exact strictAntiOn_Ioc hℏ hm hκ
  · exact strictMonoOn_Ici hℏ hm hκ
  · exact isMinOn_Ioi hℏ hm hκ
  · exact energy_at_bohr hℏ hm hκ
  · exact tendsto_nhdsGT hℏ hm
  · exact tendsto_atTop_nhdsLT hℏ hm hκ

end MathlibExt.Physics
