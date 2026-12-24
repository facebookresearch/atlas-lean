/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Actuarial.StopLossValueAtRisk

/-! Tests for the value at risk of the total cost under a stop-loss treaty: the two cases of the
formula, and the level `S_X(d)` of the "in particular" clause. -/

open MeasureTheory ProbabilityTheory Set
open Domains.Economics.Actuarial
open MathlibExt.Probability.Finance.ValueAtRisk (valueAtRisk)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {d α q : ℝ} (ρ : ℝ)

-- A retention at most `S_X⁻¹(α)`: the value at risk is the retention plus the premium.
example (hX : AEMeasurable X P) (hinj : InjOn (cdf (P.map X)) (Ioi 0)) (hd : 0 < d)
    (hα : 0 < α) (hαS : α < P.real {ω | 0 < X ω}) (hq : P.real {ω | q < X ω} = α) (hdq : d ≤ q) :
    valueAtRisk (P.map fun ω => min (X ω) d + (1 + ρ) * stopLossTransform P X d) (1 - α) =
      d + (1 + ρ) * stopLossTransform P X d := by
  rw [(valueAtRisk_totalCost_stopLoss hX hinj hd ρ hα hαS hq).1, ite_eq_left hdq]

-- A retention above `S_X⁻¹(α)`: the value at risk is `S_X⁻¹(α)` plus the premium.
example (hX : AEMeasurable X P) (hinj : InjOn (cdf (P.map X)) (Ioi 0)) (hd : 0 < d)
    (hα : 0 < α) (hαS : α < P.real {ω | 0 < X ω}) (hq : P.real {ω | q < X ω} = α) (hqd : q < d) :
    valueAtRisk (P.map fun ω => min (X ω) d + (1 + ρ) * stopLossTransform P X d) (1 - α) =
      q + (1 + ρ) * stopLossTransform P X d := by
  rw [(valueAtRisk_totalCost_stopLoss hX hinj hd ρ hα hαS hq).1, ite_eq_right (not_le.2 hqd)]

-- At the level `S_X(d)` itself the value at risk is the retention plus the premium.
example (hX : AEMeasurable X P) (hinj : InjOn (cdf (P.map X)) (Ioi 0)) (hd : 0 < d)
    (hα : 0 < α) (hαS : α < P.real {ω | 0 < X ω}) (hq : P.real {ω | q < X ω} = α)
    (hpos : 0 < P.real {ω | d < X ω}) :
    valueAtRisk (P.map fun ω => min (X ω) d + (1 + ρ) * stopLossTransform P X d)
        (1 - P.real {ω | d < X ω}) = d + (1 + ρ) * stopLossTransform P X d :=
  (valueAtRisk_totalCost_stopLoss hX hinj hd ρ hα hαS hq).2 _ ⟨hpos, le_rfl⟩
