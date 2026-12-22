/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Stellar homology, mass–luminosity scaling, and main-sequence lifetimes

This module proves `MathlibExt.Physics.homology_mass_luminosity`, formerly the wanted
statement `WantedExt.Physics.homology_mass_luminosity`: two homologous radiative
ideal-gas stars with constant opacity satisfy the density, pressure, temperature, and
luminosity scaling laws, with surface luminosity scaling as `μ ^ 4 * M ^ 3 / κ` and
main-sequence lifetimes scaling as `κ / (μ ^ 4 * M ^ 2)`. The density ratio follows by
differentiating the homology relation against mass conservation; the pressure ratio from the
mean value theorem applied to the pressure difference scaled by hydrostatic equilibrium,
which vanishes at the surface; the temperature ratio from the ideal-gas law; and the
luminosity ratio by differentiating the temperature scaling against radiative diffusion,
extended to the surface by continuity of the luminosity profiles.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], Utrecht University lecture
notes (September 2011), Section 7.4, Eq. (7.20), Eqs. (7.23)–(7.24), and Eqs. (7.28)–(7.33);
MIT OpenCourseWare, [8.284 *Modern Astrophysics*][mit], Spring 2006, readings for sessions
14 (scaling laws) and 17 (stellar evolution).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter7-8.pdf
[mit]: https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/
-/

open Set Filter Topology Real

namespace MathlibExt.Physics

-- The pinned statement keeps the radius continuity, surface radius, and pressure
-- regularity hypotheses, which this proof does not need.
set_option linter.unusedVariables false in
/-- Two homologous radiative ideal-gas stars with constant opacity satisfy the density,
pressure, temperature, and luminosity scaling laws. Stars 1 and 2 are indexed by `0` and `1`
in `Fin 2`. Their mass coordinate is `x = m / M`, and their surface luminosities are `l i 1`.
The radius profiles are continuous and strictly increasing on `[0, 1]`, vanish at the centre,
and attain the stellar radii at the surface. Density and temperature are positive on `(0, 1)`.
Pressure is continuous on `[0, 1]`, continuously differentiable on `(0, 1)`, and zero at the
surface. Mass conservation, hydrostatic equilibrium, the ideal-gas law, and radiative diffusion
hold on `(0, 1)`. Luminosity is continuous and positive on `(0, 1]`.

The interior luminosity ratio is constant and equals the surface ratio. The surface luminosity
scales as `μ ^ 4 * M ^ 3 / κ`, independently of radius and the energy-generation mechanism.
For constant luminosity and a common fuel fraction `f` and energy release per unit mass `q`,
the lifetimes `τᵢ = f * q * Mᵢ / Lᵢ` have the corresponding ratio, scaling as
`κ / (μ ^ 4 * M ^ 2)`. The common physical constants `G`, `ℛ`, `a`, and `c` are positive.
The fuel model takes `f > 0` and `q > 0`, excluding zero lifetimes in the lifetime ratio.
All density, pressure, and temperature ratios are restricted to the open interval.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], Utrecht University lecture
notes (September 2011), Section 7.4, Eq. (7.20), Eqs. (7.23)–(7.24), and Eqs. (7.28)–(7.33);
MIT OpenCourseWare, [8.284 *Modern Astrophysics*][mit], Spring 2006, readings for sessions
14 (scaling laws) and 17 (stellar evolution).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter7-8.pdf
[mit]: https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/ -/
public theorem homology_mass_luminosity
    (M R μ κ : Fin 2 → ℝ) (G ℛ a c : ℝ)
    (hM : ∀ i, 0 < M i) (hR : ∀ i, 0 < R i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r P ρ T l : Fin 2 → ℝ → ℝ)
    (hr_cont : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (hr_mono : ∀ i, StrictMonoOn (r i) (Icc 0 1))
    (hr_zero : ∀ i, r i 0 = 0) (hr_surface : ∀ i, r i 1 = R i)
    (hρ_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < ρ i x)
    (hT_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < T i x)
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 1))
    (hP_diff : ∀ i, ContDiffOn ℝ 1 (P i) (Ioo 0 1))
    (hP_surface : ∀ i, P i 1 = 0)
    (hMass : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (r i) (M i / (4 * π * r i x ^ 2 * ρ i x)) x)
    (hHydro : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (P i) (-G * M i ^ 2 * x / (4 * π * r i x ^ 4)) x)
    (hGas : ∀ i, ∀ x ∈ Ioo 0 1, P i x = ℛ * ρ i x * T i x / μ i)
    (hRadiative : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T i y ^ 4)
        (-(3 * M i * κ i * l i x) / (16 * π ^ 2 * a * c * r i x ^ 4)) x)
    (hl_cont : ∀ i, ContinuousOn (l i) (Ioc 0 1))
    (hl_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < l i x)
    (hHomology : ∀ x ∈ Ioc 0 1, r 1 x / r 0 x = R 1 / R 0) :
    let L₁ := l 0 1
    let L₂ := l 1 1
    (∀ x ∈ Ioo 0 1,
      ρ 1 x / ρ 0 x = (M 1 / M 0) * ((R 1 / R 0) ^ 3)⁻¹ ∧
      P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ ∧
      T 1 x / T 0 x = (μ 1 / μ 0) * (M 1 / M 0) * (R 1 / R 0)⁻¹ ∧
      l 1 x / l 0 x = L₂ / L₁) ∧
    L₂ / L₁ = (μ 1 / μ 0) ^ 4 * (M 1 / M 0) ^ 3 * (κ 1 / κ 0)⁻¹ ∧
    (∀ f q : ℝ, 0 < f → 0 < q →
      let τ₁ := f * q * M 0 / L₁
      let τ₂ := f * q * M 1 / L₂
      τ₂ / τ₁ = (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0))
    := by
  set cR := R 1 / R 0 with hcR
  set cM := M 1 / M 0 with hcM
  set cμ := μ 1 / μ 0 with hcμ
  set cκ := κ 1 / κ 0 with hcκ
  have hM0 : 0 < M 0 := hM 0
  have hM1 : 0 < M 1 := hM 1
  have hR0 : 0 < R 0 := hR 0
  have hR1 : 0 < R 1 := hR 1
  have hμ0 : 0 < μ 0 := hμ 0
  have hμ1 : 0 < μ 1 := hμ 1
  have hκ0 : 0 < κ 0 := hκ 0
  have hκ1 : 0 < κ 1 := hκ 1
  have hM0n : M 0 ≠ 0 := ne_of_gt hM0
  have hμ0n : μ 0 ≠ 0 := ne_of_gt hμ0
  have hμ1n : μ 1 ≠ 0 := ne_of_gt hμ1
  have hκ0n : κ 0 ≠ 0 := ne_of_gt hκ0
  have hℛn : ℛ ≠ 0 := ne_of_gt hℛ
  have han : a ≠ 0 := ne_of_gt ha
  have hcn : c ≠ 0 := ne_of_gt hc
  have hπn : π ≠ 0 := ne_of_gt Real.pi_pos
  have hcRn : cR ≠ 0 := by rw [hcR]; exact div_ne_zero (ne_of_gt hR1) (ne_of_gt hR0)
  have hcMn : cM ≠ 0 := by rw [hcM]; exact div_ne_zero (ne_of_gt hM1) hM0n
  have hcμn : cμ ≠ 0 := by rw [hcμ]; exact div_ne_zero (ne_of_gt hμ1) hμ0n
  have hcκn : cκ ≠ 0 := by rw [hcκ]; exact div_ne_zero (ne_of_gt hκ1) hκ0n
  have hcR3 : cR ^ 3 ≠ 0 := pow_ne_zero 3 hcRn
  have hcR4 : cR ^ 4 ≠ 0 := pow_ne_zero 4 hcRn
  have hM10 : M 1 = cM * M 0 := (div_eq_iff hM0n).mp hcM.symm
  have hμ10 : μ 1 = cμ * μ 0 := (div_eq_iff hμ0n).mp hcμ.symm
  have hκ10 : κ 1 = cκ * κ 0 := (div_eq_iff hκ0n).mp hcκ.symm
  have hμflip : μ 0 / μ 1 = cμ⁻¹ := by rw [hcμ, inv_div]
  have hr_pos : ∀ i, ∀ x ∈ Ioo (0:ℝ) 1, 0 < r i x := by
    intro i x hx
    have h0mem : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hxmem : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2.le⟩
    have hlt := (hr_mono i) h0mem hxmem hx.1
    rw [hr_zero i] at hlt
    exact hlt
  have hhom : ∀ x ∈ Ioo (0:ℝ) 1, r 1 x = cR * r 0 x := by
    intro x hx
    have hIOC : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hr0n : r 0 x ≠ 0 := ne_of_gt (hr_pos 0 x hx)
    exact (div_eq_iff hr0n).mp (hHomology x hIOC)
  have hρ_ratio : ∀ x ∈ Ioo (0:ℝ) 1, ρ 1 x / ρ 0 x = cM * (cR ^ 3)⁻¹ := by
    intro x hx
    have hr0 : 0 < r 0 x := hr_pos 0 x hx
    have hr1 : 0 < r 1 x := hr_pos 1 x hx
    have hρ0 : 0 < ρ 0 x := hρ_pos 0 x hx
    have hρ1 : 0 < ρ 1 x := hρ_pos 1 x hx
    have hr0n : r 0 x ≠ 0 := ne_of_gt hr0
    have hr1n : r 1 x ≠ 0 := ne_of_gt hr1
    have hρ0n : ρ 0 x ≠ 0 := ne_of_gt hρ0
    have hρ1n : ρ 1 x ≠ 0 := ne_of_gt hρ1
    have d0 : 4 * π * r 0 x ^ 2 * ρ 0 x ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hπn) (pow_ne_zero 2 hr0n)) hρ0n
    have d1 : 4 * π * r 1 x ^ 2 * ρ 1 x ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hπn) (pow_ne_zero 2 hr1n)) hρ1n
    have hev : r 1 =ᶠ[𝓝 x] (fun y => cR * r 0 y) :=
      eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun y hy => hhom y hy)
    have h1' : HasDerivAt (r 1) (cR * (M 0 / (4 * π * r 0 x ^ 2 * ρ 0 x))) x :=
      ((hMass 0 x hx).const_mul cR).congr_of_eventuallyEq hev
    have heq : M 1 / (4 * π * r 1 x ^ 2 * ρ 1 x)
        = cR * (M 0 / (4 * π * r 0 x ^ 2 * ρ 0 x)) := (hMass 1 x hx).unique h1'
    have e1 : M 1 * (4 * π * r 0 x ^ 2 * ρ 0 x)
        = cR * M 0 * (4 * π * r 1 x ^ 2 * ρ 1 x) := by
      field_simp at heq ⊢
      linear_combination heq
    rw [hhom x hx] at e1
    have hD : (4:ℝ) * π * r 0 x ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hπn) (pow_ne_zero 2 hr0n)
    have e2 : (M 1 * ρ 0 x) * ((4 * π) * r 0 x ^ 2)
        = (cR ^ 3 * M 0 * ρ 1 x) * ((4 * π) * r 0 x ^ 2) := by
      linear_combination e1
    have key : M 1 * ρ 0 x = cR ^ 3 * M 0 * ρ 1 x := mul_right_cancel₀ hD e2
    rw [hcM]
    field_simp
    linear_combination -key
  have hP_eq : ∀ x ∈ Ioo (0:ℝ) 1, P 1 x = (cM ^ 2 * (cR ^ 4)⁻¹) * P 0 x := by
    intro x hx
    have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1.le le_rfl
    have hCg : ContinuousOn (P 1 - fun x => (cM ^ 2 * (cR ^ 4)⁻¹) * P 0 x)
        (Icc x 1) :=
      ((hP_cont 1).mono hsub).sub
        (((hP_cont 0).mono hsub).const_mul (cM ^ 2 * (cR ^ 4)⁻¹))
    have hD : ∀ y ∈ Ioo x 1,
        HasDerivAt (P 1 - fun x => (cM ^ 2 * (cR ^ 4)⁻¹) * P 0 x) 0 y := by
      intro y hy
      have hy0 : y ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hx.1 hy.1, hy.2⟩
      have hH1 := hHydro 1 y hy0
      have hH0 := hHydro 0 y hy0
      have key : -G * M 1 ^ 2 * y / (4 * π * r 1 y ^ 4)
          = (cM ^ 2 * (cR ^ 4)⁻¹)
            * (-G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4)) := by
        have hr0y : 0 < r 0 y := hr_pos 0 y hy0
        have hcr0 : cR * r 0 y ≠ 0 := mul_ne_zero hcRn (ne_of_gt hr0y)
        have e0 : (4:ℝ) * π * r 0 y ^ 4 ≠ 0 := mul_ne_zero
          (mul_ne_zero (by norm_num) hπn) (pow_ne_zero 4 (ne_of_gt hr0y))
        have e1 : (4:ℝ) * π * (cR * r 0 y) ^ 4 ≠ 0 := mul_ne_zero
          (mul_ne_zero (by norm_num) hπn) (pow_ne_zero 4 hcr0)
        rw [hhom y hy0, hM10]
        field_simp
      have hsub' := hH1.sub (hH0.const_mul (cM ^ 2 * (cR ^ 4)⁻¹))
      have h0 : -G * M 1 ^ 2 * y / (4 * π * r 1 y ^ 4)
          - (cM ^ 2 * (cR ^ 4)⁻¹) * (-G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4))
          = 0 := by
        rw [key]
        exact sub_self _
      rw [h0] at hsub'
      exact hsub'
    obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hx.2 hCg hD
    rw [Pi.sub_apply, Pi.sub_apply, hP_surface 1, hP_surface 0] at hdeq
    simp only [mul_zero, sub_zero] at hdeq
    have hpos : (0:ℝ) < 1 - x := by linarith [hx.2]
    have hne : (1:ℝ) - x ≠ 0 := ne_of_gt hpos
    field_simp at hdeq ⊢
    linarith
  have hP0_pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < P 0 x := by
    intro x hx
    have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1.le le_rfl
    have hC := (hP_cont 0).mono hsub
    have hD : ∀ y ∈ Ioo x 1, HasDerivAt (P 0)
        (-G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4)) y :=
      fun y hy => hHydro 0 y ⟨lt_trans hx.1 hy.1, hy.2⟩
    have hv : ∀ y ∈ Ioo x 1, -G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4) < 0 := by
      intro y hy
      have hy0 : y ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hx.1 hy.1, hy.2⟩
      have hr0y : 0 < r 0 y := hr_pos 0 y hy0
      have hypos : (0:ℝ) < y := hy0.1
      have hpos : (0:ℝ) < G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4) := by positivity
      have hneg : -G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4)
          = -(G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4)) := by ring
      rw [hneg]
      linarith
    obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope _
      (fun y => -G * M 0 ^ 2 * y / (4 * π * r 0 y ^ 4)) hx.2 hC hD
    rw [hP_surface 0] at hdeq
    have hpos : (0:ℝ) < 1 - x := by linarith [hx.2]
    have hd0 : d ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hx.1 hd.1, hd.2⟩
    have hrd : r 0 d ≠ 0 := ne_of_gt (hr_pos 0 d hd0)
    have hvc : -G * M 0 ^ 2 * d / (4 * π * r 0 d ^ 4) < 0 := hv d hd
    have hdeq2 : P 0 x = -(-G * M 0 ^ 2 * d / (4 * π * r 0 d ^ 4)) * (1 - x) := by
      field_simp at hdeq ⊢
      linear_combination hdeq
    rw [hdeq2]
    exact mul_pos (neg_pos.mpr hvc) hpos
  have hP_ratio : ∀ x ∈ Ioo (0:ℝ) 1,
      P 1 x / P 0 x = cM ^ 2 * (cR ^ 4)⁻¹ := by
    intro x hx
    have hP0n : P 0 x ≠ 0 := ne_of_gt (hP0_pos x hx)
    have hPe := hP_eq x hx
    field_simp at hPe ⊢
    linear_combination hPe
  have hT_ratio : ∀ x ∈ Ioo (0:ℝ) 1, T 1 x / T 0 x = cμ * cM * cR⁻¹ := by
    intro x hx
    have hP0n : P 0 x ≠ 0 := ne_of_gt (hP0_pos x hx)
    have hρ0 : 0 < ρ 0 x := hρ_pos 0 x hx
    have hρ1 : 0 < ρ 1 x := hρ_pos 1 x hx
    have hρ0n : ρ 0 x ≠ 0 := ne_of_gt hρ0
    have hρ1n : ρ 1 x ≠ 0 := ne_of_gt hρ1
    have e1 := hGas 1 x hx
    have e0 := hGas 0 x hx
    have hP := hP_eq x hx
    have hρ : ρ 1 x = (cM * (cR ^ 3)⁻¹) * ρ 0 x :=
      (div_eq_iff hρ0n).mp (hρ_ratio x hx)
    have t1 : T 1 x = P 1 x * μ 1 / (ℛ * ρ 1 x) := by
      field_simp at e1 ⊢
      linear_combination -e1
    have t0 : T 0 x = P 0 x * μ 0 / (ℛ * ρ 0 x) := by
      field_simp at e0 ⊢
      linear_combination -e0
    rw [t1, t0, hP, hρ, hμ10]
    field_simp
  have hT_eq : ∀ x ∈ Ioo (0:ℝ) 1, T 1 x = (cμ * cM * cR⁻¹) * T 0 x := by
    intro x hx
    have hT0n : T 0 x ≠ 0 := ne_of_gt (hT_pos 0 x hx)
    exact (div_eq_iff hT0n).mp (hT_ratio x hx)
  have hl_ratio : ∀ x ∈ Ioo (0:ℝ) 1, l 1 x / l 0 x = cμ ^ 4 * cM ^ 3 * cκ⁻¹ := by
    intro x hx
    have hr0 : 0 < r 0 x := hr_pos 0 x hx
    have hl0 : 0 < l 0 x := hl_pos 0 x ⟨hx.1, hx.2.le⟩
    have hr0n : r 0 x ≠ 0 := ne_of_gt hr0
    have hl0n : l 0 x ≠ 0 := ne_of_gt hl0
    have hev : (fun y => T 1 y ^ 4) =ᶠ[𝓝 x]
        (fun y => (cμ * cM * cR⁻¹) ^ 4 * T 0 y ^ 4) :=
      eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun y hy => by
        have hTy := hT_eq y hy
        have hpt : T 1 y ^ 4 = (cμ * cM * cR⁻¹) ^ 4 * T 0 y ^ 4 := by
          rw [hTy]
          ring
        exact hpt)
    have h1' : HasDerivAt (fun y => T 1 y ^ 4)
        ((cμ * cM * cR⁻¹) ^ 4 * (-(3 * M 0 * κ 0 * l 0 x)
          / (16 * π ^ 2 * a * c * r 0 x ^ 4))) x :=
      ((hRadiative 0 x hx).const_mul ((cμ * cM * cR⁻¹) ^ 4)).congr_of_eventuallyEq
        hev
    have heq : -(3 * M 1 * κ 1 * l 1 x) / (16 * π ^ 2 * a * c * r 1 x ^ 4)
        = (cμ * cM * cR⁻¹) ^ 4 * (-(3 * M 0 * κ 0 * l 0 x)
          / (16 * π ^ 2 * a * c * r 0 x ^ 4)) := (hRadiative 1 x hx).unique h1'
    have hK4 : (cμ * cM * cR⁻¹) ^ 4 = cμ ^ 4 * cM ^ 4 * (cR ^ 4)⁻¹ := by
      field_simp
    rw [hhom x hx, hM10, hκ10, hK4] at heq
    have e1 : (-(3 * (cM * M 0) * (cκ * κ 0) * l 1 x)
        * (16 * π ^ 2 * a * c * r 0 x ^ 4)) * cR ^ 4
        = (cμ ^ 4 * cM ^ 4) * (-(3 * M 0 * κ 0 * l 0 x))
          * (16 * π ^ 2 * a * c * (cR * r 0 x) ^ 4) := by
      field_simp at heq ⊢
      linear_combination heq
    have hX : 3 * cM * M 0 * κ 0 * (16 * π ^ 2 * a * c * r 0 x ^ 4) * cR ^ 4
        ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hcMn) hM0n) hκ0n)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (pow_ne_zero 2 hπn)) han) hcn) (pow_ne_zero 4 hr0n))) hcR4
    have e2 : (l 1 x * cκ)
        * (3 * cM * M 0 * κ 0 * (16 * π ^ 2 * a * c * r 0 x ^ 4) * cR ^ 4)
        = (cμ ^ 4 * cM ^ 3 * l 0 x)
          * (3 * cM * M 0 * κ 0 * (16 * π ^ 2 * a * c * r 0 x ^ 4) * cR ^ 4) := by
      linear_combination -e1
    have key : l 1 x * cκ = cμ ^ 4 * cM ^ 3 * l 0 x := mul_right_cancel₀ hX e2
    field_simp
    linear_combination key
  have hl_eq : ∀ x ∈ Ioo (0:ℝ) 1,
      l 1 x = (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 x := by
    intro x hx
    have hl0n : l 0 x ≠ 0 := ne_of_gt (hl_pos 0 x ⟨hx.1, hx.2.le⟩)
    exact (div_eq_iff hl0n).mp (hl_ratio x hx)
  have hL : l 1 1 = (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 1 := by
    have hgC : ContinuousOn (l 1 - fun x => (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 x)
        (Ioc 0 1) :=
      (hl_cont 1).sub ((hl_cont 0).const_mul (cμ ^ 4 * cM ^ 3 * cκ⁻¹))
    have hg0 : ∀ x ∈ Ioo (0:ℝ) 1,
        (l 1 - fun x => (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 x) x = 0 := by
      intro x hx
      rw [Pi.sub_apply, hl_eq x hx, sub_self]
    have hmem : (1:ℝ) ∈ Ioc 0 1 := ⟨by norm_num, le_rfl⟩
    have htend : Tendsto (l 1 - fun x => (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 x)
        (𝓝[Ioo (0:ℝ) 1] 1)
        (𝓝 ((l 1 - fun x => (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 x) 1)) :=
      (hgC.continuousWithinAt hmem).mono_left (nhdsWithin_mono 1 Ioo_subset_Ioc_self)
    have hev0 : (fun _ => (0:ℝ)) =ᶠ[𝓝[Ioo (0:ℝ) 1] 1]
        (l 1 - fun x => (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 x) :=
      eventually_of_mem self_mem_nhdsWithin (fun x hx => (hg0 x hx).symm)
    have htend0 : Tendsto (l 1 - fun x => (cμ ^ 4 * cM ^ 3 * cκ⁻¹) * l 0 x)
        (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0) := Tendsto.congr' hev0 tendsto_const_nhds
    have hne : (𝓝[Ioo (0:ℝ) 1] 1).NeBot := by
      rw [show Ioo (0:ℝ) 1 = Ioi 0 ∩ Iio 1 from rfl, nhdsWithin_inter,
        nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1)),
        inf_of_le_right nhdsWithin_le_nhds]
      exact nhdsWithin_Iio_neBot le_rfl
    have hg1 := @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne htend htend0
    rw [Pi.sub_apply] at hg1
    exact sub_eq_zero.mp hg1
  have hL1pos : 0 < l 0 1 := hl_pos 0 1 ⟨by norm_num, le_rfl⟩
  have hL1n : l 0 1 ≠ 0 := ne_of_gt hL1pos
  have hLratio : l 1 1 / l 0 1 = cμ ^ 4 * cM ^ 3 * cκ⁻¹ := by
    field_simp at hL ⊢
    linear_combination hL
  intro L₁ L₂
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hρ_ratio x hx
    · exact hP_ratio x hx
    · exact hT_ratio x hx
    · have h1 := hl_ratio x hx
      have h2 := hLratio
      change l 1 x / l 0 x = l 1 1 / l 0 1
      rw [h1, h2]
  · change l 1 1 / l 0 1 = cμ ^ 4 * cM ^ 3 * cκ⁻¹
    exact hLratio
  · intro f q hf hq
    change (f * q * M 1 / l 1 1) / (f * q * M 0 / l 0 1)
      = (μ 0 / μ 1) ^ 4 * (cM ^ 2)⁻¹ * cκ
    have hfn : f ≠ 0 := ne_of_gt hf
    have hqn : q ≠ 0 := ne_of_gt hq
    have hcM2 : cM ^ 2 ≠ 0 := pow_ne_zero 2 hcMn
    have hKLn : cμ ^ 4 * cM ^ 3 * cκ⁻¹ ≠ 0 := mul_ne_zero
      (mul_ne_zero (pow_ne_zero 4 hcμn) (pow_ne_zero 3 hcMn)) (inv_ne_zero hcκn)
    rw [hμflip, hL, hM10]
    field_simp

end MathlibExt.Physics
