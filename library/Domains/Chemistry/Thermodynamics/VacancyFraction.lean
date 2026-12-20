/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.QuantityCalculus

/-!
# Equilibrium vacancy fraction in the dilute regime

The dilute equilibrium vacancy fraction and the mean vacancy count, with their closed forms.
-/

namespace Domains.Chemistry.Thermodynamics.VacancyFraction

/-- For positive dimensionless prefactor $A$, formation enthalpy per vacancy $H_v$, Boltzmann
constant $k_B$, and absolute temperature $T$, the dilute equilibrium vacancy fraction is
$A\exp(-H_v/(k_B T))$. -/
@[expose] public noncomputable def vacancyFraction
    (A H_v k_B : ℝ) (T : Temperature)
    (hT : 0 < T.toReal) (_hA : 0 < A) (_hH_v : 0 < H_v) (_hk_B : 0 < k_B) : ℝ :=
  A * _root_.Chemistry.QuantityCalculus.boltzmannFactor ⟨H_v / k_B⟩ T hT

/-- The real-valued mean vacancy count for a positive site count in the dilute equilibrium
model, defined as the site count times the vacancy fraction. -/
@[expose] public noncomputable def vacancyCount
    (N A H_v k_B : ℝ) (T : Temperature)
    (_hN : 0 < N) (hT : 0 < T.toReal) (hA : 0 < A)
    (hH_v : 0 < H_v) (hk_B : 0 < k_B) : ℝ :=
  N * vacancyFraction A H_v k_B T hT hA hH_v hk_B

/-- The reusable dilute equilibrium model agrees with
`x_v = A * exp (-H_v / (k_B * T))` and `n_v = A * N * exp (-H_v / (k_B * T))`.
All model parameters are positive; `vacancyCount` is defined as `N * vacancyFraction`.

`H_v` is energy per vacancy, not molar enthalpy, and uses the same energy unit as
`k_B * T.toReal`. The input `H_v / k_B` to `boltzmannFactor` and the absolute temperature
`T` are expressed in kelvin. The dimensionless prefactor `A` is outside the factor.
The count is a real-valued mean, not necessarily integral. No probability distribution or
quantitative dilution threshold is specified.

Source: MIT OpenCourseWare, 3.091SC Introduction to Solid State Chemistry (Fall 2010), archived
Lecture Notes #6, *The Imperfect Solid State*, p. 4, equation (2); p. 6 discusses dilute vacancy
populations. The source uses sites per mole; the same ratio applies to a positive total site count.
-/
public theorem equilibrium_vacancy_fraction
    (N A H_v k_B : ℝ) (T : Temperature)
    (hN : 0 < N) (hT : 0 < T.toReal) (hA : 0 < A)
    (hH_v : 0 < H_v) (hk_B : 0 < k_B) :
    vacancyFraction A H_v k_B T hT hA hH_v hk_B =
      A * Real.exp (-(H_v / (k_B * T.toReal))) ∧
    vacancyCount N A H_v k_B T hN hT hA hH_v hk_B =
      A * N * Real.exp (-(H_v / (k_B * T.toReal))) := by
  have h : vacancyFraction A H_v k_B T hT hA hH_v hk_B =
      A * Real.exp (-(H_v / (k_B * T.toReal))) := by
    rw [← div_div]
    rfl
  refine ⟨h, ?_⟩
  change N * vacancyFraction A H_v k_B T hT hA hH_v hk_B = _
  rw [h]
  ring

/-- **The dilute equilibrium vacancy fraction is positive.** The prefactor $A$ is positive and the
Boltzmann factor is an exponential, so $x_v > 0$ for every positive choice of the parameters.

Source: the positivity is derived here, for the model of MIT OpenCourseWare, 3.091SC Introduction
to Solid State Chemistry (Fall 2010), archived Lecture Notes #6, *The Imperfect Solid State*, p. 4,
equation (2). -/
public theorem vacancyFraction_pos
    (A H_v k_B : ℝ) (T : Temperature)
    (hT : 0 < T.toReal) (hA : 0 < A) (hH_v : 0 < H_v) (hk_B : 0 < k_B) :
    0 < vacancyFraction A H_v k_B T hT hA hH_v hk_B := by
  rw [(equilibrium_vacancy_fraction 1 A H_v k_B T one_pos hT hA hH_v hk_B).1]
  exact mul_pos hA (Real.exp_pos _)

/-- **The dilute equilibrium mean vacancy count is positive.** The site count $N$ and the vacancy
fraction are positive, so $n_v > 0$ for every positive choice of the parameters.

Source: the positivity is derived here, for the model of MIT OpenCourseWare, 3.091SC Introduction
to Solid State Chemistry (Fall 2010), archived Lecture Notes #6, *The Imperfect Solid State*, p. 4,
equation (2). -/
public theorem vacancyCount_pos
    (N A H_v k_B : ℝ) (T : Temperature)
    (hN : 0 < N) (hT : 0 < T.toReal) (hA : 0 < A) (hH_v : 0 < H_v) (hk_B : 0 < k_B) :
    0 < vacancyCount N A H_v k_B T hN hT hA hH_v hk_B :=
  mul_pos hN (vacancyFraction_pos A H_v k_B T hT hA hH_v hk_B)

/-- **The mean vacancy count per site is the vacancy fraction.** Since the site count $N$ is
positive, the defining relation $n_v = N x_v$ is equivalent to $n_v / N = x_v$.

Source: the equivalent form is derived here, for the model of MIT OpenCourseWare, 3.091SC
Introduction to Solid State Chemistry (Fall 2010), archived Lecture Notes #6, *The Imperfect Solid
State*, p. 4, equation (2), whose ratio is taken per total site count. -/
public theorem vacancyCount_div_eq_vacancyFraction
    (N A H_v k_B : ℝ) (T : Temperature)
    (hN : 0 < N) (hT : 0 < T.toReal) (hA : 0 < A) (hH_v : 0 < H_v) (hk_B : 0 < k_B) :
    vacancyCount N A H_v k_B T hN hT hA hH_v hk_B / N =
      vacancyFraction A H_v k_B T hT hA hH_v hk_B :=
  mul_div_cancel_left₀ _ hN.ne'

end Domains.Chemistry.Thermodynamics.VacancyFraction
