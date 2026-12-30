/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Domains.Chemistry.Transport.CatalystSlab
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds

/-!
# Internal effectiveness factor of a first-order catalyst slab

For positive diffusivity `D`, reaction constant `k`, half-thickness `L` and surface
concentration `cs`, a solution of the slab boundary-value problem has Thiele modulus
`Φ = L * sqrt (k / D) > 0` and mean normalized reaction rate
`η = (1 / L) * ∫ x in 0..L, k * c x / (k * cs) = tanh Φ / Φ`. The same factor equals the
surface-flux ratio `D * c' L / (k * L * cs)`, and the total reaction rate equals the surface
flux. The factor `g Φ = tanh Φ / Φ` satisfies `0 < g Φ < 1` for `Φ > 0`; `Φ * g Φ` tends to
one at infinity with `g` asymptotic to `1 / Φ`; `g` has right limit one at zero, extended
continuously by `g₀ 0 = 1`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, §7.4.2:
Equation 7.34 with `q = 0` and boundary conditions (pp. 370–371), Equations 7.36–7.37 (p. 371),
Table 7.3 and Equation 7.40 (p. 372); Thiele modulus, Equation 7.18.
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/
-/

namespace Chemistry.Transport

open Filter Set
open scoped Topology

/-- **Internal effectiveness factor of a first-order catalyst slab.** For positive diffusivity
`D`, reaction constant `k`, half-thickness `L`, and surface concentration `cs`, a solution of the
boundary-value problem in `firstOrderReactionDiffusion_slab_iff` has Thiele modulus
`Φ = L * sqrt (k / D) > 0`. Its mean reaction rate, normalized at `cs`, is
`η = (1 / L) * ∫ x in 0..L, k * c x / (k * cs) = tanh Φ / Φ`. The same factor is
`D * c' L / (k * L * cs)`, with total reaction rate equal to surface flux. The named derivative
`c'` and the steady balance use derivatives within the closed interval, including its endpoints.

For every positive modulus, `0 < g Φ < 1`, where `g Φ = tanh Φ / Φ`. At infinity,
`Φ * g Φ` tends to one and `g Φ` is asymptotic to `1 / Φ`. At zero, `g` has right limit one;
setting its value there to one gives a continuous extension. This rate-limited limit does not
evaluate the defining reaction-rate ratio at `k = 0`, where it is `0 / 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, §7.4.2:
Equation 7.34 with `q = 0` and boundary conditions (pp. 370–371), Equations 7.36–7.37 (p. 371),
Table 7.3 and Equation 7.40 (p. 372); Thiele modulus, Equation 7.18.
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/ -/
public theorem effectivenessFactor_slab {D k L cs : ℝ} {c c' : ℝ → ℝ}
    (hD : 0 < D) (hk : 0 < k) (hL : 0 < L) (hcs : 0 < cs)
    (hc : ∀ x ∈ Icc 0 L, HasDerivWithinAt c (c' x) (Icc 0 L) x)
    (hc' : ∀ x ∈ Icc 0 L, HasDerivWithinAt c' (k * c x / D) (Icc 0 L) x)
    (hmid : c' 0 = 0) (hsurf : c L = cs) :
    let Φ := L * Real.sqrt (k / D)
    let η := (1 / L) * ∫ x in 0..L, k * c x / (k * cs)
    let g := fun φ : ℝ ↦ Real.tanh φ / φ
    let g₀ := fun φ : ℝ ↦ if φ = 0 then 1 else g φ
    0 < Φ ∧
      η = g Φ ∧
      η = D * c' L / (k * L * cs) ∧
      (∫ x in 0..L, k * c x) = D * c' L ∧
      (∀ φ : ℝ, 0 < φ → 0 < g φ ∧ g φ < 1) ∧
      Tendsto (fun φ ↦ φ * g φ) atTop (𝓝 1) ∧
      Asymptotics.IsEquivalent atTop g (fun φ ↦ 1 / φ) ∧
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Continuous g₀ ∧ g₀ 0 = 1
    := by
  intro Φ η g g₀
  have hΦ : 0 < Φ := mul_pos hL (Real.sqrt_pos.mpr (div_pos hk hD))
  -- Integrate the steady balance, using ordinary derivatives only in the interior.
  have hflux : (∫ x in 0..L, k * c x) = D * c' L := by
    have hcont : ContinuousOn c (Icc 0 L) := fun x hx ↦ (hc x hx).continuousWithinAt
    simpa only [intervalIntegral.integral_div, hmid, sub_zero, div_eq_iff hD.ne', mul_comm D] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
        (fun x hx ↦ (hc' x hx).continuousWithinAt)
        (fun x hx ↦ (hc' x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
        (ContinuousOn.intervalIntegrable_of_Icc hL.le ((hcont.const_mul k).div_const D))
  refine ⟨hΦ, ?_, ?_, hflux, ?_, ?_, ?_, ?_, ?_, ite_eq_left rfl⟩
  · -- Rescale the cosh profile from [0, L] to [0, Φ].
    have hprofile := (firstOrderReactionDiffusion_slab_iff hD hk.le hL cs c).mp
      ⟨c', hc, hc', hmid, hsurf⟩
    have hcongr : (∫ x in 0..L, k * c x / (k * cs)) =
        ∫ x in 0..L, Real.cosh (Φ / L * x) / Real.cosh Φ := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hL.le]
      intro x hx
      simp only [hprofile hx, ite_eq_right hk.ne', div_mul_eq_mul_div, Φ]
      field_simp
    have hcosh : (∫ x in 0..Φ, Real.cosh x) = Real.sinh Φ := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ Real.hasDerivAt_sinh x) (Real.continuous_cosh.intervalIntegrable 0 Φ)
    unfold η g
    rw [hcongr, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_left Real.cosh (div_ne_zero hΦ.ne' hL.ne'),
      mul_zero, div_mul_cancel₀ _ hL.ne', hcosh, smul_eq_mul, Real.tanh_eq_sinh_div_cosh]
    field_simp
  · unfold η
    rw [intervalIntegral.integral_div, hflux]
    field_simp
  · intro φ hφ
    have ht : 0 < Real.tanh φ := by simpa using Real.strictMono_tanh hφ
    refine ⟨div_pos ht hφ, (div_lt_one hφ).2 ?_⟩
    calc
      Real.tanh φ < Real.tanh φ + Real.tanh φ ^ 3 / 3 := lt_add_of_pos_right _ (by positivity)
      _ ≤ Real.artanh (Real.tanh φ) :=
        Real.add_pow_three_div_three_le_artanh ht.le (Real.tanh_lt_one φ)
      _ = φ := Real.artanh_tanh φ
  · exact Real.tendsto_tanh_atTop.congr' ((eventually_ne_atTop (0 : ℝ)).mono
      fun φ hφ ↦ (mul_div_cancel₀ (Real.tanh φ) hφ).symm)
  · exact ((Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).2 Real.tendsto_tanh_atTop).div
      (Asymptotics.IsEquivalent.refl (u := fun φ : ℝ ↦ φ))
  · simpa [g, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_tanh 0).tendsto_slope_zero_right
  · have heq : g₀ = dslope Real.tanh 0 := by
      funext φ
      by_cases hφ : φ = 0
      · simp [g₀, hφ, (Real.hasDerivAt_tanh 0).deriv]
      · simp [g₀, g, hφ, dslope_of_ne, slope_def_field]
    rw [heq, ← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨(Real.contDiff_tanh (n := 1)).continuous.continuousOn,
      (Real.hasDerivAt_tanh 0).differentiableAt⟩

end Chemistry.Transport
