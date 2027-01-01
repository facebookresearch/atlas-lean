/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Booker curve for pore pressure during undrained cycling

The observations determine the reference cycle count. The curve uses this count and a shape
parameter to predict a ratio, without requiring the predictions to match the other readings.
-/

namespace CyclePressure

open Real Set

/-- At a real cycle count $t$, divide the pore-pressure rise in kPa by the initial effective
confinement of $100$ kPa. Only values at observed counts represent measurements.

Source: D.-H. Hsiao and C.-C. Lin, *Effects of the Properties of Fines on the Pore Water Pressure
Generation Characteristics of Sand–Silt–Clay Mixtures during Cyclic Loading*, *Applied Sciences*
13 (2023), 8126 (§2.2, p. 5, Eq. (1) and p. 6, Fig. 2; §3.2.1, pp. 13–14,
Table 4) (not read; unverified). -/
@[expose] public noncomputable def measured (rise : ℝ → ℝ) (t : ℝ) : ℝ := rise t / 100

/-- The reference count $L$ is positive and is the least of the actual observation counts
`times` at which the measured pore-pressure ratio equals one. This criterion for initial
liquefaction is specific to the test. We allow a real reference count by convention.

Source: D.-H. Hsiao and C.-C. Lin, *Effects of the Properties of Fines on the Pore Water Pressure
Generation Characteristics of Sand–Silt–Clay Mixtures during Cyclic Loading*, *Applied Sciences*
13 (2023), 8126 (§3.2.1, pp. 13–14, Table 4) (not read; unverified). -/
@[expose] public def threshold (times : Set ℝ) (rise : ℝ → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ IsLeast {t ∈ times | measured rise t = 1} L

/-- The Booker curve predicts the pore-pressure ratio at any real cycle count $N ∈ [0,L]$,
including fractions of a cycle. For reference count $L > 0$ and shape parameter $β > 0$, it is
$\frac{2}{\pi}\arcsin((N/L)^{1/(2β)})$. This uses `Real.rpow` with zero to a positive power
equal to zero, and `Real.arcsin` on its principal branch in radians. The arguments `_hL` and
`_hβ` enforce the physical domain even though Lean's division and power are total.

For Liugui sand with or without fines, the test uses saturated specimens consolidated with
drainage, then cycled without drainage in a triaxial cell under load control with sinusoidal
stress at $1$ Hz. Here $L$ is the first observed cycle count at which the pressure rise in kPa
divided by the initial effective confinement of $100$ kPa equals one. The sand–gravel study
uses a different criterion.

Source: D.-H. Hsiao and C.-C. Lin, *Effects of the Properties of Fines on the Pore Water Pressure
Generation Characteristics of Sand–Silt–Clay Mixtures during Cyclic Loading*, *Applied Sciences*
13 (2023), 8126 (§2.2, p. 5, Eq. (1) and p. 6, Fig. 2; §2.3, pp. 6, 8–9; §3.2.1, pp. 13–14,
Table 4; §3.2.2, pp. 18–19, Figs. 14–15) (not read; unverified).

Source: A. Pokhrel and G. Chiaro, *Pore Water Pressure Generation and Energy Dissipation
Characteristics of Sand–Gravel Mixtures Subjected to Cyclic Loading*, *Geotechnics* 4 (2024)
(§§2.1–2.2, pp. 1284–1286, Table 2; §§3.1–3.2, pp. 1287–1289, Eq. (2) and Fig. 4),
for the separate comparison only (not read; unverified). -/
@[expose] public noncomputable def model (L β : ℝ) (_hL : 0 < L) (_hβ : 0 < β)
    (N : Icc 0 L) : ℝ :=
  2 / π * Real.arcsin ((N.val / L) ^ (1 / (2 * β)))

/-- Let $L > 0$ be the first observed count with unit ratio and $β > 0$ the shape parameter.
The measured ratio is the rise in kPa divided by $100$. The count $L$ belongs to `times`,
has ratio one and precedes or equals every observation with ratio one, as given by `IsLeast`.
For all real $N ∈ [0,L]$ the model gives $\frac{2}{\pi}\arcsin((N/L)^{1/(2β)})$.
Its values lie in $[0,1]$, with values zero at $0$ and one at $L$. These bounds and endpoints
are derived here using `Real.rpow_nonneg`, `Real.rpow_le_one`, `Real.arcsin_nonneg`,
`Real.arcsin_le_arcsin`, `Real.zero_rpow`, `Real.one_rpow`, `Real.arcsin_zero` and
`Real.arcsin_one`.

Source: D.-H. Hsiao and C.-C. Lin, *Effects of the Properties of Fines on the Pore Water Pressure
Generation Characteristics of Sand–Silt–Clay Mixtures during Cyclic Loading*, *Applied Sciences*
13 (2023), 8126 (§2.2, p. 5, Eq. (1) and p. 6, Fig. 2; §3.2.1, pp. 13–14,
Table 4) (not read; unverified). -/
public theorem rules (times : Set ℝ) (rise : ℝ → ℝ) (L β : ℝ) (h : threshold times rise L)
    (hb : 0 < β) :
    (∀ t, measured rise t = rise t / 100) ∧ L ∈ times ∧ measured rise L = 1 ∧
    (∀ t ∈ times, measured rise t = 1 → L ≤ t) ∧
    (∀ N : Icc 0 L, model L β h.1 hb N = 2 / π * Real.arcsin ((N.val / L) ^ (1 / (2 * β)))) ∧
    (∀ N : Icc 0 L, model L β h.1 hb N ∈ Icc (0 : ℝ) 1) ∧
    model L β h.1 hb ⟨0, le_rfl, h.1.le⟩ = 0 ∧ model L β h.1 hb ⟨L, h.1.le, le_rfl⟩ = 1 := by
  refine ⟨fun _ ↦ rfl, h.2.1.1, h.2.1.2, fun _ ht he ↦ h.2.2 ⟨ht, he⟩, fun _ ↦ rfl, ?_⟩
  have he : 0 < 1 / (2 * β) := one_div_pos.mpr (mul_pos zero_lt_two hb)
  have hs : 2 / π * (π / 2) = 1 := by rw [div_mul_div_cancel₀ pi_ne_zero, div_self two_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro N
    have hN := div_nonneg N.property.1 h.1.le
    have hu := Real.rpow_le_one hN ((div_le_one h.1).mpr N.property.2) he.le
    have hc := (div_pos zero_lt_two pi_pos).le
    refine ⟨mul_nonneg hc (Real.arcsin_nonneg.mpr (Real.rpow_nonneg hN _)), ?_⟩
    exact (mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin hu) hc).trans_eq
      (by rw [Real.arcsin_one, hs])
  · simp only [model, zero_div, Real.zero_rpow he.ne', Real.arcsin_zero, mul_zero]
  · simp only [model, div_self h.1.ne', Real.one_rpow, Real.arcsin_one, hs]

end CyclePressure
