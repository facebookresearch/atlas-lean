/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EquivariantPeriod.System
import MathlibExt.Dynamics.EquivariantPeriod.Monotonicity
import MathlibExt.Dynamics.EquivariantPeriod.Nesting
import MathlibExt.Dynamics.EquivariantPeriod.Return

/-!
# Strict decrease of the period in the equivariant family

The amplitude distinguishes nested orbits. The least period is the integral of
the reciprocal angular speed over one turn, and this integral decreases strictly
with amplitude. The field here has nonlinear coefficient one.

For the general statement see A. Gasull and D. Rojas, *Monotonous period function
for equivariant differential equations with homogeneous nonlinearities*, Theorem A,
[arXiv:2411.12408](https://arxiv.org/abs/2411.12408).
-/

open MathlibExt.Dynamics.EquivariantPeriod

namespace MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

/--
Resolved true: Gasull and Rojas (Theorem A) prove that for all positive integers `n` and `k` the
period function of the center at the origin of `ż = i z + a (z z̄)ⁿ z^{k+1}`, `a ≠ 0`, is
monotonically decreasing (here `a = 1`); the decrease is strict, since their proof shows that the
derivative of the period function has no zeros. Source: A. Gasull, Some open problems in low
dimensional dynamical systems, SeMA J. 78 (2021), arXiv:2012.02524, Problem 16; resolution: A.
Gasull and D. Rojas, Monotonous period function for equivariant differential equations with
homogeneous nonlinearities, Mediterr. J. Math. 22 (2025), article 112; arXiv:2411.12408, Theorem A:
the period function of the center at the origin of ż = iz + a(zz̄)ⁿz^{k+1}, with n and k positive
integers and 0 ≠ a ∈ ℂ, is monotonous decreasing; it starts at 2π at the origin and tends to 2(k +
n)π/(k + 2n) at the boundary of the period annulus; proof of Theorem B, Proposition 2.1 and Lemma
3.1: the derivative of the period function has no zeros, https://doi.org/10.1007/s00009-025-02879-2.
-/
public theorem periodFunctionDecreasing_holds : periodFunctionDecreasing := by
  intro n k hn hk z₁ z₂ T₁ T₂ h₁ h₂ h hT₁ hT₂
  have hA := A_pos hn hk (show z₁ ≠ 0 from h₁.2) (U_pos_of_mem_periodAnnulus hn hk h₁)
  have hlt := amplitude_lt_of_inside hn hk h₁ h₂ h hT₂
  rw [period_eq_integral hn hk h₂ hT₂, period_eq_integral hn hk h₁ hT₁]
  exact turnTime_lt (a_pos hn hk) (a_lt_half hn hk) hk hA hlt

end MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted
