/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching a grey stratosphere to a moist troposphere

The local balance gives an implicit relation between the infrared flux and the
tropopause temperature. No choice of saturation curve or equilibrium branch is needed.
-/

namespace EarthScience

/-- **Ingersoll's grey tropopause relation.** In a plane-parallel atmosphere sunlight
is absorbed only at the ground. A single vapour with constant mass absorption coefficient
`K > 0` supplies the infrared opacity. Its mass fraction is uniform in the hydrostatic
stratosphere in radiative equilibrium. Temperature and vapour concentration are continuous
where the stratosphere meets the nearly saturated convective troposphere.

At the tropopause let `T` be absolute temperature, `τ` vertical infrared optical depth
measured from space, `pv` the vapour partial pressure and `ps T` its saturation pressure.
Write `F` for the constant net upward infrared flux in the stratosphere, `σ` for the
Stefan–Boltzmann constant, `g` for gravity and `m` and `mv` for the mean molecular weight
of the mixture and the molecular weight of the vapour.

Take `F`, `σ`, `T`, `τ`, `K`, `m`, `mv`, `g`, `pv` and `ps T` strictly positive. Let `μ`
be the relative humidity with `0 < μ ≤ 1`. Assume the Eddington temperature law
`σ * T ^ 4 = F / 2 * (1 + 3 / 2 * τ)`, the hydrostatic depth `τ = K * pv * mv / (m * g)`
and the humidity relation `pv = μ * ps T`.

Then `F / (2 * σ) = T ^ 4 / (1 + ps T / p₀)` with `p₀ = 2 * m * g / (3 * μ * K * mv)`.
The algebraic substitution permits small values of `μ` even though these fall outside
the near-saturation regime. The sign conditions on `F`, `T`, `pv` and `ps T` and the upper
bound on `μ` specify the physical domain. The elimination uses the other positivity
assumptions.

Source: [A. P. Ingersoll, *The Runaway Greenhouse: A History of Water on Venus*
(§2, p. 1192, (1), (2a), matching between (2c) and (3), (3) and the humidity
substitution below it, p. 1193, (4))][ingersoll1969runaway]. -/
public theorem ingersoll_tropopause_matching
    {F σ T τ K m mv g μ pv : ℝ} {ps : ℝ → ℝ}
    (_hF : 0 < F) (hσ : 0 < σ) (_hT : 0 < T) (hτ : 0 < τ)
    (hK : 0 < K) (hm : 0 < m) (hmv : 0 < mv) (hg : 0 < g)
    (hμ : 0 < μ) (_hμle : μ ≤ 1) (_hpv : 0 < pv) (_hps : 0 < ps T)
    (hradiation : σ * T ^ 4 = F / 2 * (1 + 3 / 2 * τ))
    (hdepth : τ = K * pv * mv / (m * g)) (hhumidity : pv = μ * ps T) :
    let p₀ := 2 * m * g / (3 * μ * K * mv)
    F / (2 * σ) = T ^ 4 / (1 + ps T / p₀) := by
  intro p₀
  have h₀ : 0 < p₀ := by
    dsimp only [p₀]
    positivity
  have hratio : ps T / p₀ = 3 / 2 * τ := by
    apply (div_eq_iff h₀.ne').2
    dsimp only [p₀]
    rw [hdepth, hhumidity, div_mul_div_comm, div_mul_div_comm]
    have hden : 0 < 2 * (m * g) * (3 * μ * K * mv) := by positivity
    apply (eq_div_iff hden.ne').2
    ring
  have hσ₂ : 0 < 2 * σ := by positivity
  have hfactor : 0 < 1 + 3 / 2 * τ := by positivity
  rw [hratio, div_eq_div_iff hσ₂.ne' hfactor.ne']
  calc
    _ = 2 * (F / 2 * (1 + 3 / 2 * τ)) := by ring
    _ = 2 * (σ * T ^ 4) := by rw [hradiation]
    _ = _ := by ring

end EarthScience
