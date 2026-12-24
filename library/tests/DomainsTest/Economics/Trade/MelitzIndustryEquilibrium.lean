/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.MelitzIndustryEquilibrium

/-!
# Tests for the Melitz industry equilibrium

The profit identity of the equilibrium conditions holds at every positive productivity, since
revenue net of the variable input cost is `r(φ) / σ = B φ^(σ - 1)`. Under the equilibrium
conditions the firm at the cutoff makes zero profit and aggregate revenue equals spending, so the
conditions fail whenever revenue differs from spending.
-/

open MeasureTheory
open scoped ENNReal

namespace DomainsTest.Economics.Trade.MelitzIndustryEquilibrium

open WantedExt.Economics.MelitzIndustryEquilibriumWanted

/-- Revenue net of the variable and fixed input costs is `B φ^(σ - 1) - w f` at every positive
productivity `φ`, for any demand shifter `A`. -/
theorem profit_identity (σ w A f φ : ℝ) (hσ : 1 < σ) (hw : 0 < w) (hφ : 0 < φ) :
    melitzProfit (melitzProfitShift σ w A) w f σ φ =
      melitzPrice σ w φ * cesDemand A σ (melitzPrice σ w φ) -
        w * melitzLabor f (cesDemand A σ (melitzPrice σ w φ)) φ := by
  have hs : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσ0.ne'
  have hsne : σ - 1 ≠ 0 := hs.ne'
  have hφne : φ ≠ 0 := hφ.ne'
  set p := melitzPrice σ w φ with hp_def
  have hp : 0 < p := by
    rw [hp_def, melitzPrice]
    exact mul_pos (div_pos hσ0 hs) (div_pos hw hφ)
  have hwφ : w / φ = p * ((σ - 1) / σ) := by
    rw [hp_def, melitzPrice]
    field_simp
  have h1 : p ^ (-σ) * p = p ^ (1 - σ) := by
    rw [show (1 - σ) = -σ + 1 by ring, Real.rpow_add hp, Real.rpow_one]
  have e2 : (σ - 1) ^ (1 - σ) = ((σ - 1) ^ (σ - 1))⁻¹ := by
    rw [show (1 - σ) = -(σ - 1) by ring, Real.rpow_neg hs.le]
  have e3 : φ ^ (1 - σ) = (φ ^ (σ - 1))⁻¹ := by
    rw [show (1 - σ) = -(σ - 1) by ring, Real.rpow_neg hφ.le]
  have hσσ : σ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hσ0 _).ne'
  have hss : (σ - 1) ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hφs : φ ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hφ _).ne'
  have h2 : p ^ (1 - σ) * σ⁻¹ = (σ - 1) ^ (σ - 1) / σ ^ σ * w ^ (1 - σ) * φ ^ (σ - 1) := by
    rw [hp_def, melitzPrice, Real.mul_rpow (div_pos hσ0 hs).le (div_pos hw hφ).le,
      Real.div_rpow hσ0.le hs.le, Real.div_rpow hw.le hφ.le, Real.rpow_sub hσ0 1 σ,
      Real.rpow_one, e2, e3]
    field_simp
  have key : p * (A * p ^ (-σ)) - w * (f + A * p ^ (-σ) / φ) =
      A * (p ^ (1 - σ) * σ⁻¹) - w * f := by
    rw [← h1]
    have hw' : w * (A * p ^ (-σ) / φ) = A * p ^ (-σ) * (w / φ) := by ring
    rw [mul_add, hw', hwφ]
    field_simp
    ring
  rw [melitzProfit, melitzProfitShift, cesDemand, melitzLabor, key, h2]
  ring

section Equilibrium

variable (σ w X P f fE : ℝ) (G : Measure ℝ) (φstar ME M L R Prof : ℝ)

/-- The first condition, the profit identity, holds for every parameter with `1 < σ` and
`0 < w`. -/
example (hσ : 1 < σ) (hw : 0 < w) : ∀ φ ∈ Set.Ioi (0 : ℝ),
    melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φ =
      melitzPrice σ w φ * cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ) -
        w * melitzLabor f (cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ)) φ :=
  fun φ hφ' => profit_identity σ w _ f φ hσ hw hφ'

/-- Under the equilibrium conditions, the firm at the cutoff makes zero profit. -/
example (h : melitzEquilibriumConditions σ w X P f fE G φstar ME M L R Prof) :
    melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φstar = 0 := by
  obtain ⟨-, hzp, -⟩ := h
  rw [melitzProfit, hzp, sub_self]

/-- When aggregate revenue differs from spending, the equilibrium conditions fail. -/
example (hR : R ≠ X) : ¬melitzEquilibriumConditions σ w X P f fE G φstar ME M L R Prof :=
  fun h => hR h.2.2.2.2.2.2.2.2.1

end Equilibrium

end DomainsTest.Economics.Trade.MelitzIndustryEquilibrium
