/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit

/-!
# Tests for the singular limit of FitzHugh–Nagumo travelling pulses

Concrete instances: a point of the U-shaped Hopf curve for `ε = 1/100`, the double
heteroclinic connections of the fast subsystem, the singular double heteroclinic connection
at `p*`, a singular homoclinic orbit at `p = 0` and none at the end points `p₋` and `p*`.
-/

namespace DomainsTest.Biology.Neuroscience.FitzHughNagumoSingularLimit

open Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit

/-- For `ε = 1/100`, the equilibrium at the inflection point `x₁* = 11/30` (`f'(x₁*) = 91/300`)
is a Hopf point at the wave speed `s = √(27/160)`, as the closed form (21) predicts. -/
example : (g (11 / 30), √(27 / 160)) ∈ hopfCurve (1 / 100) := by
  rw [mem_hopfCurve_iff (by norm_num), eqX_g]
  have hs : √(27 / 160 : ℝ) ^ 2 = 27 / 160 := Real.sq_sqrt (by norm_num)
  refine ⟨Real.sqrt_pos.2 (by norm_num), by norm_num [df], ?_⟩
  rw [hs]; norm_num [df]

/-- No Hopf point lies over `p = 0 < p₋`. -/
example (ε s : ℝ) (hε : 0 < ε) : (0, s) ∉ hopfCurve ε := fun h => by
  have := (mem_Ioo_of_mem_hopfCurve hε h).1
  have hm : 0 < pMinus := by rw [pMinus_eq]; linarith [sqrt91_lt]
  exact absurd this (not_lt.2 (by simpa using hm.le))

/-- In the plane `y = 0`, the fast subsystem with `s = 0` has a double heteroclinic connection
at `p = p̄* = -209/3375`, and none at `p = 0`. -/
example : HasDoubleHeteroclinic 0 pBarStar 0 ∧ ¬ HasDoubleHeteroclinic 0 0 0 := by
  refine ⟨(hasDoubleHeteroclinic_iff _ _).2 (by ring), fun h => ?_⟩
  have := (hasDoubleHeteroclinic_iff 0 0).1 h
  norm_num [pBarStar] at this

/-- The full system has a singular double heteroclinic connection at `p*`. -/
example : HasSingularDoubleHeteroclinic pStar :=
  (hasSingularDoubleHeteroclinic_iff _).2 (Or.inl rfl)

/-- `p = 0` lies between `p*` and `p₋`, so the full system has a singular homoclinic orbit
there, with the explicit speed `frontSpeed 0`. -/
example : HasSingularHomoclinic 0 (frontSpeed 0) := by
  have h1 : pStar < 0 := by rw [pStar_eq]; linarith [lt_sqrt273]
  have h2 : 0 < pMinus := by rw [pMinus_eq]; linarith [sqrt91_lt]
  exact singularHomoclinic_ends.2.1 0 h1 h2

/-- There is no singular homoclinic orbit at `p = p₋` or at `p = p*`, for any wave speed. -/
example (s : ℝ) : ¬ HasSingularHomoclinic pMinus s ∧ ¬ HasSingularHomoclinic pStar s :=
  ⟨fun h => lt_irrefl _ (singularHomoclinic_ends.1 _ _ h).2,
    fun h => lt_irrefl _ (singularHomoclinic_ends.1 _ _ h).1⟩

/-- The singular homoclinic curve ends at height `s* = √910 / 20` over `p₋`. -/
example : frontSpeed pMinus = sStar := by
  simp only [frontSpeed, eqX_pMinus, frontSpeedOf_xFoldMinus]

end DomainsTest.Biology.Neuroscience.FitzHughNagumoSingularLimit
