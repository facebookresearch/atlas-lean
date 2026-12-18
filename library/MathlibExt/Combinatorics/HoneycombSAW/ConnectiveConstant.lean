/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.HammersleyWelsh

/-!
# The connective constant of the honeycomb lattice equals √(2 + √2)
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

/-- The inverse of the critical activity $(2\cos(\pi/8))^{-1}$ is $\sqrt{2+\sqrt{2}}$. -/
theorem criticalActivity_inv : criticalActivity⁻¹ = Real.sqrt (2 + Real.sqrt 2) := by
  rw [criticalActivity, inv_inv, Real.cos_pi_div_eight]
  ring

theorem criticalActivity_pos : 0 < criticalActivity := by
  rw [← inv_pos, criticalActivity_inv]
  positivity

/-- **The honeycomb connective constant.** `connectiveConstant`, the infimum over $n \ge 1$ of
$c_n^{1/n}$ with $c_n$ = `sawCount n`, equals $\sqrt{2+\sqrt{2}}$.

Source: H. Duminil-Copin and S. Smirnov, Ann. of Math. 175 (2012), 1653–1665. -/
theorem connectiveConstant_eq : connectiveConstant = Real.sqrt (2 + Real.sqrt 2) := by
  rw [← criticalActivity_inv]
  have hc := criticalActivity_pos
  refine le_antisymm ?_ (le_connectiveConstant_of_not_summable hc not_summable_sawCount_critical)
  by_contra hle
  have hlt := not_le.1 hle
  have hμ : 0 < connectiveConstant := (inv_pos.2 hc).trans hlt
  obtain ⟨x, hx₁, hx₂⟩ := exists_between ((inv_lt_comm₀ hc hμ).1 hlt)
  have hx : 0 < x := (inv_pos.2 hμ).trans hx₁
  exact absurd (connectiveConstant_le_of_summable hx (summable_sawCount_of_lt hx hx₂))
    (not_le.2 ((inv_lt_comm₀ hμ hx).1 hx₁))

end Combinatorics.HoneycombSAW
