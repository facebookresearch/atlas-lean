/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
public import PhyslibExt.FluidDynamics.PerfectGasPorts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Prandtl relation and Rankine–Hugoniot adiabat

## i. Overview

Normal-shock branch ratios and critical-energy equalities give Prandtl's relation,
the actual Mach-number inequalities, and the Hugoniot compression bound and limit.

## ii. Main results

- `PhyslibExt.Physics.prandtl_rankine_hugoniot_adiabat`.

## iii. References

R. Courant and K. O. Friedrichs, *Supersonic Flow and Shock Waves*
(Interscience, 1948; Springer, 1976), Sections 63–67,
https://doi.org/10.1007/978-1-4684-9364-1;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987),
Sections 85 and 89, pp. 322–335; J. D. Anderson, *Modern Compressible Flow*,
3rd ed. (McGraw-Hill, 2003), Chapter 3.
-/

public section

open Filter Topology

namespace PhyslibExt.Physics

/-- **Prandtl relation and Rankine–Hugoniot adiabat across a normal shock.**
Let `γ > 1` and `R > 0` be the heat-capacity ratio and specific gas constant of a
calorically perfect gas. Let two distinct states `(ρ1, u1, p1, T1)` and
`(ρ2, u2, p2, T2)` have positive densities, pressures, absolute temperatures and
normal velocities, and satisfy `FluidDynamics.PerfectGasPorts.IsNormalShockJump`.
For a positive critical sonic speed `aStar`, assume
`(γ + 1) / (2 * (γ - 1)) * aStar ^ 2 = γ / (γ - 1) * (p1 / ρ1) + u1 ^ 2 / 2`
and the same equality with the downstream state.

The velocities are unequal and satisfy Prandtl's relation `u1 * u2 = aStar ^ 2`.
With actual sound speeds `sqrt (γ * R * Tj)` and Mach numbers
`Mj = |uj| / sqrt (γ * R * Tj)`, `M1 > 1` implies
`u1 > aStar`, `u2 < aStar` and `M2 < 1`.

The density ratio lies on the Hugoniot adiabat:
`ρ2 / ρ1 = ((γ + 1) * p2 + (γ - 1) * p1) / ((γ - 1) * p2 + (γ + 1) * p1)`
and `ρ2 / ρ1 = H (p2 / p1)`, where
`H(q) = (q + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * q + 1)`.
For compression `p2 > p1`, `1 < ρ2 / ρ1 < (γ + 1) / (γ - 1)`.
The strong-shock limit is the limit of this real function `H` as its pressure-ratio
argument tends to positive infinity, and equals `(γ + 1) / (γ - 1)`.
This upper limit equals `6` for `γ = 7 / 5` and `4` for `γ = 5 / 3`.

Sources: R. Courant and K. O. Friedrichs, *Supersonic Flow and Shock Waves*
(Interscience, 1948; Springer, 1976), Sections 63–67,
https://doi.org/10.1007/978-1-4684-9364-1;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987),
Sections 85 and 89, pp. 322–335; J. D. Anderson, *Modern Compressible Flow*,
3rd ed. (McGraw-Hill, 2003), Chapter 3. -/
public theorem prandtl_rankine_hugoniot_adiabat
    (γ R ρ1 u1 p1 T1 ρ2 u2 p2 T2 aStar : ℝ)
    (hγ : 1 < γ) (hR : 0 < R)
    (hρ1 : 0 < ρ1) (hp1 : 0 < p1) (hT1 : 0 < T1) (hu1 : 0 < u1)
    (hρ2 : 0 < ρ2) (hp2 : 0 < p2) (hT2 : 0 < T2) (hu2 : 0 < u2)
    (hjump : FluidDynamics.PerfectGasPorts.IsNormalShockJump
      γ R ρ1 u1 p1 T1 ρ2 u2 p2 T2)
    (hnt : ¬(ρ2 = ρ1 ∧ u2 = u1 ∧ p2 = p1 ∧ T2 = T1))
    (haStar : 0 < aStar)
    (hcritical1 : (γ + 1) / (2 * (γ - 1)) * aStar ^ 2 =
      γ / (γ - 1) * (p1 / ρ1) + u1 ^ 2 / 2)
    (hcritical2 : (γ + 1) / (2 * (γ - 1)) * aStar ^ 2 =
      γ / (γ - 1) * (p2 / ρ2) + u2 ^ 2 / 2) :
    let M1 := |u1| / Real.sqrt (γ * R * T1)
    let M2 := |u2| / Real.sqrt (γ * R * T2)
    let H : ℝ → ℝ := fun q =>
      (q + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * q + 1)
    (u1 ≠ u2 ∧ u1 * u2 = aStar ^ 2) ∧
    (1 < M1 → aStar < u1 ∧ u2 < aStar ∧ M2 < 1) ∧
    (ρ2 / ρ1 = ((γ + 1) * p2 + (γ - 1) * p1) /
      ((γ - 1) * p2 + (γ + 1) * p1) ∧ ρ2 / ρ1 = H (p2 / p1)) ∧
    (p1 < p2 → 1 < ρ2 / ρ1 ∧ ρ2 / ρ1 < (γ + 1) / (γ - 1)) ∧
    Tendsto H atTop (𝓝 ((γ + 1) / (γ - 1))) ∧
    (γ = 7 / 5 → (γ + 1) / (γ - 1) = 6) ∧
    (γ = 5 / 3 → (γ + 1) / (γ - 1) = 4)
    := by
  dsimp only
  have hg : 0 < γ := by linarith
  have hgm : 0 < γ - 1 := by linarith
  have hgp : 0 < γ + 1 := by linarith
  have hA1 : 0 < γ * R * T1 := mul_pos (mul_pos hg hR) hT1
  have hA2 : 0 < γ * R * T2 := mul_pos (mul_pos hg hR) hT2
  have hs1 := Real.sqrt_pos.2 hA1
  have hs2 := Real.sqrt_pos.2 hA2
  have hsq1 := Real.sq_sqrt hA1.le
  have hsq2 := Real.sq_sqrt hA2.le
  obtain hself | ⟨hr, hp, _, _⟩ :=
    FluidDynamics.PerfectGasPorts.normalShock_classification hγ hR hρ1 hT1 hρ2 hT2
      hsq1 rfl hjump
  · exact False.elim (hnt hself)
  obtain ⟨hgas1, hgas2, hmass, hmom, _⟩ := hjump
  have hne : u1 ≠ u2 := by
    intro heq
    have hρ : ρ2 = ρ1 := by
      apply mul_right_cancel₀ (ne_of_gt hu1)
      simpa [← heq] using hmass.symm
    have hpress : p2 = p1 := by
      rw [hρ, ← heq] at hmom
      linarith
    have htemp : T2 = T1 := by
      apply mul_left_cancel₀ (ne_of_gt (mul_pos hρ1 hR))
      rw [hρ, hpress] at hgas2
      linear_combination hgas1 - hgas2
    exact hnt ⟨hρ, heq.symm, hpress, htemp⟩
  have hmach : (|u1| / Real.sqrt (γ * R * T1)) ^ 2 = u1 ^ 2 / (γ * R * T1) := by
    rw [div_pow, abs_of_pos hu1, hsq1]
  rw [hmach] at hr hp
  have hD : 0 < (γ - 1) * (u1 ^ 2 / (γ * R * T1)) + 2 := by positivity
  have hratio : ρ2 / ρ1 = u1 / u2 := by
    apply (div_eq_div_iff (ne_of_gt hρ1) (ne_of_gt hu2)).2
    linear_combination -hmass
  have hv : (γ + 1) * (u1 * u2) = (γ - 1) * u1 ^ 2 + 2 * (γ * R * T1) := by
    rw [hr] at hratio
    dsimp [FluidDynamics.PerfectGasPorts.shockDensityRatio] at hratio
    have hc := (div_eq_div_iff (ne_of_gt hD) (ne_of_gt hu2)).mp hratio
    field_simp at hc
    linear_combination hc
  have hc1 : (γ + 1) * aStar ^ 2 = 2 * (γ * R * T1) + (γ - 1) * u1 ^ 2 := by
    rw [hgas1] at hcritical1
    field_simp at hcritical1
    linear_combination hcritical1
  have hc2 : (γ + 1) * aStar ^ 2 = 2 * (γ * R * T2) + (γ - 1) * u2 ^ 2 := by
    rw [hgas2] at hcritical2
    field_simp at hcritical2
    linear_combination hcritical2
  have hpr : u1 * u2 = aStar ^ 2 := by
    apply mul_left_cancel₀ (ne_of_gt hgp)
    linarith
  have hHden : 0 < (γ - 1) * p2 + (γ + 1) * p1 := by positivity
  have hp' : p2 * (γ + 1) = p1 * (2 * γ * (u1 ^ 2 / (γ * R * T1)) - (γ - 1)) := by
    simpa [mul_comm] using (div_eq_div_iff (ne_of_gt hp1) (ne_of_gt hgp)).mp hp
  have hH : ρ2 / ρ1 = ((γ + 1) * p2 + (γ - 1) * p1) /
      ((γ - 1) * p2 + (γ + 1) * p1) := by
    rw [hr]
    apply (div_eq_div_iff (ne_of_gt hD) (ne_of_gt hHden)).2
    linear_combination -2 * hp'
  refine ⟨⟨hne, hpr⟩, ?_, ⟨hH, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro hM
    rw [abs_of_pos hu1] at hM
    have hsound : Real.sqrt (γ * R * T1) < u1 := by
      simpa using (lt_div_iff₀ hs1).mp hM
    have hsquare : γ * R * T1 < u1 ^ 2 := by nlinarith only [hsound, hsq1, hs1]
    have hastarSq : aStar ^ 2 < u1 ^ 2 := by
      apply (mul_lt_mul_iff_of_pos_left hgp).mp
      nlinarith only [hc1, hsquare]
    have hastar : aStar < u1 := by nlinarith only [hastarSq, haStar, hu1]
    have hdown : u2 < aStar := by
      have hmul := mul_lt_mul_of_pos_right hastar hu2
      nlinarith only [hpr, hmul, haStar]
    have hdownSq : u2 ^ 2 < aStar ^ 2 := by nlinarith only [hdown, hu2, haStar]
    have hmul := mul_lt_mul_of_pos_left hdownSq hgp
    have hsubsonicSq : u2 ^ 2 < γ * R * T2 := by nlinarith only [hc2, hmul]
    have hsubsonic : u2 < Real.sqrt (γ * R * T2) := by
      nlinarith only [hsubsonicSq, hsq2, hs2, hu2]
    refine ⟨hastar, hdown, ?_⟩
    rw [abs_of_pos hu2]
    exact (div_lt_one hs2).2 hsubsonic
  · rw [hH]
    have hden : 0 < (γ - 1) / (γ + 1) * (p2 / p1) + 1 := by positivity
    field_simp
  · intro hcompression
    rw [hH]
    constructor
    · apply (lt_div_iff₀ hHden).2
      linarith
    · apply (div_lt_div_iff₀ hHden hgm).2
      nlinarith only [mul_pos hg hp1]
  · let c := (γ - 1) / (γ + 1)
    have hc : c ≠ 0 := ne_of_gt (div_pos hgm hgp)
    have hinv : Tendsto (fun q : ℝ => 1 / q) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop 1
    have hlim : Tendsto (fun q : ℝ => (1 + c * (1 / q)) / (c + 1 / q))
        atTop (𝓝 (1 / c)) := by
      have hnum : Tendsto (fun q : ℝ => 1 + c * (1 / q)) atTop (𝓝 (1 + c * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      have hden : Tendsto (fun q : ℝ => c + 1 / q) atTop (𝓝 (c + 0)) :=
        tendsto_const_nhds.add hinv
      simpa only [Pi.div_def, mul_zero, add_zero] using
        hnum.div hden (by simpa using hc)
    have hval : 1 / c = (γ + 1) / (γ - 1) := by
      dsimp [c]
      field_simp
    rw [← hval]
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    dsimp [c]
    field_simp
  · intro h
    rw [h]
    norm_num
  · intro h
    rw [h]
    norm_num

end PhyslibExt.Physics
