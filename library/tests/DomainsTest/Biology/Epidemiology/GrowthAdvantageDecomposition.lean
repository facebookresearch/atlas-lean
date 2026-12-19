/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.GrowthAdvantageDecomposition
import Mathlib.Tactic.NormNum

/-!
# Tests for the decomposition of a variant's growth advantage

Three non-degenerate instances of `growthAdvantage_decomposition`, with
`β = 1/2`, `D > 0` and immune fraction `Ω ∈ (0, 1)` throughout:

* a generic instance with `S = 3/4` (`Ω = 1/4`), `τ = 1/2`, `ε = 1/2`, `D = 4`,
  `ρ = 9/32` and `Rw = 3/2`, on which the normalized identity, both solved
  forms, the tradeoff, the admissibility equivalence and the decrease in `Ω`
  are all exercised: the tradeoff is evaluated at `t = 0 < 1` (evasion values
  `9/4` and `-3/8`) and the decrease at `ω = 1/4 < 1/2` (required evasions
  `1/2` and `1/6`);
* an instance with `τ = 0` (`S = 1/2`, `ε = 1/4`, `D = 2`, `ρ = 1/16`,
  `Rw = 1/2`, `Ω = 1/2`) for the closed form
  `ε = (1 - Ω) * ρ * D / (Ω * Rw)`;
* an instance with `ε = 0` (`S = 1/2`, `τ = 1/4`, `D = 2`, `ρ = 1/16`,
  `Rw = 1/2`, `Ω = 1/2`) for the closed form `τ = ρ * D / Rw`.
-/

namespace DomainsTest.Biology.Epidemiology.GrowthAdvantageDecomposition

open Domains.Biology.Epidemiology.GrowthAdvantageDecomposition

-- The generic instance: `β = 1/2`, `S = 3/4`, `τ = 1/2`, `ε = 1/2`, `D = 4`,
-- `ρ = 9/32`, `Rw = 3/2`, `Ω = 1/4`.
theorem instanceA :
    ((9 / 32) * 4 / (3 / 2) : ℝ)
        = (1 + 1 / 2) * (1 + (1 / 2) * (1 / 4) / (1 - 1 / 4)) - 1
      ∧ ((0 : ℝ) < 1 / 4 →
        ((1 / 2 : ℝ)
            = (1 - 1 / 4) / (1 / 4)
              * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1))
        ∧ ((1 : ℝ) + 1 / 2
          = (1 + (9 / 32) * 4 / (3 / 2))
            / (1 + (1 / 2) * (1 / 4) / (1 - 1 / 4)))
        ∧ ((0 : ℝ) < 9 / 32 →
          StrictAntiOn
            ((fun t : ℝ =>
              (1 - 1 / 4) / (1 / 4)
                * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + t) - 1)) : ℝ → ℝ)
            (Set.Ioi (-1))
          ∧ ((1 / 2 : ℝ) = 0
            → (1 / 2 : ℝ) = (1 - 1 / 4) * (9 / 32) * 4 / ((1 / 4) * (3 / 2)))
          ∧ ((1 / 2 : ℝ) = 0 → (1 / 2 : ℝ) = (9 / 32) * 4 / (3 / 2))
          ∧ ((1 / 2 : ℝ) ≤ 1
            ↔ ((1 : ℝ) - 1 / 4) * (1 + (9 / 32) * 4 / (3 / 2)) ≤ 1 + 1 / 2)
          ∧ (((1 : ℝ) + 1 / 2 < 1 + (9 / 32) * 4 / (3 / 2)) → StrictAntiOn
            ((fun ω : ℝ =>
              (1 - ω) / ω * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1)) :
              ℝ → ℝ)
            (Set.Ioo 0 1)))) :=
  growthAdvantage_decomposition (1 / 2) (3 / 4) (1 / 2) (1 / 2) 4 (9 / 32)
    (3 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The normalized identity on the generic instance.
theorem instanceA_identity :
    ((9 / 32) * 4 / (3 / 2) : ℝ)
      = (1 + 1 / 2) * (1 + (1 / 2) * (1 / 4) / (1 - 1 / 4)) - 1 :=
  instanceA.1

-- Both sides of the identity equal `3/4`.
example : ((9 / 32) * 4 / (3 / 2) : ℝ) = 3 / 4 := by norm_num

-- Both sides of the identity equal `3/4`.
example : ((1 : ℝ) + 1 / 2) * (1 + (1 / 2) * (1 / 4) / (1 - 1 / 4)) - 1
    = 3 / 4 := by
  norm_num

-- The solved form for `ε` on the generic instance.
theorem instanceA_solvedEps :
    (1 / 2 : ℝ)
      = (1 - 1 / 4) / (1 / 4) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1) :=
  (instanceA.2 (by norm_num)).1

-- The right-hand side indeed evaluates to `ε = 1/2`.
example :
    (((1 : ℝ) - 1 / 4) / (1 / 4) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1)
      : ℝ) = 1 / 2 := by
  norm_num

-- The solved form for `1 + τ` on the generic instance.
theorem instanceA_solvedTau :
    (1 : ℝ) + 1 / 2
      = (1 + (9 / 32) * 4 / (3 / 2)) / (1 + (1 / 2) * (1 / 4) / (1 - 1 / 4)) :=
  (instanceA.2 (by norm_num)).2.1

-- The right-hand side indeed evaluates to `1 + τ = 3/2`.
example :
    (((1 : ℝ) + (9 / 32) * 4 / (3 / 2)) / (1 + (1 / 2) * (1 / 4) / (1 - 1 / 4))
      : ℝ) = 3 / 2 := by
  norm_num

-- The transmissibility–evasion tradeoff on the generic instance.
theorem instanceA_tradeoff : StrictAntiOn
    (fun t : ℝ =>
      (1 - 1 / 4) / (1 / 4) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + t) - 1))
    (Set.Ioi (-1)) :=
  ((instanceA.2 (by norm_num)).2.2 (by norm_num)).1

-- The tradeoff at `t = 0 < 1`: the evasion values are `9/4` and `-3/8`.
example : ((1 : ℝ) - 1 / 4) / (1 / 4)
      * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1) - 1)
    < (1 - 1 / 4) / (1 / 4) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 0) - 1) :=
  instanceA_tradeoff (Set.mem_Ioi.mpr (by norm_num))
    (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)

-- The evasion value at `t = 1` is `-3/8`.
example :
    (((1 : ℝ) - 1 / 4) / (1 / 4) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1) - 1)
      : ℝ) = -3 / 8 := by
  norm_num

-- The evasion value at `t = 0` is `9/4`.
example :
    (((1 : ℝ) - 1 / 4) / (1 / 4) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 0) - 1)
      : ℝ) = 9 / 4 := by
  norm_num

-- The admissibility equivalence on the generic instance.
theorem instanceA_adm :
    (1 / 2 : ℝ) ≤ 1
      ↔ ((1 : ℝ) - 1 / 4) * (1 + (9 / 32) * 4 / (3 / 2)) ≤ 1 + 1 / 2 :=
  ((instanceA.2 (by norm_num)).2.2 (by norm_num)).2.2.2.1

-- Forward: `ε = 1/2 ≤ 1` gives `(1 - Ω) * (1 + ρ * D / Rw) ≤ 1 + τ`.
example : ((1 : ℝ) - 1 / 4) * (1 + (9 / 32) * 4 / (3 / 2)) ≤ 1 + 1 / 2 :=
  instanceA_adm.mp (by norm_num)

-- Backward: the bound gives back `ε ≤ 1`.
example : (1 / 2 : ℝ) ≤ 1 :=
  instanceA_adm.mpr (by norm_num)

-- The decrease of the required evasion in `Ω` on the generic instance.
theorem instanceA_decrease : StrictAntiOn
    (fun ω : ℝ =>
      (1 - ω) / ω * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1))
    (Set.Ioo 0 1) :=
  ((instanceA.2 (by norm_num)).2.2 (by norm_num)).2.2.2.2 (by norm_num)

-- The decrease at `ω = 1/4 < 1/2`: the required evasions are `1/2` and `1/6`.
example : ((1 : ℝ) - 1 / 2) / (1 / 2)
      * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1)
    < (1 - 1 / 4) / (1 / 4)
      * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1) :=
  instanceA_decrease (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩) (by norm_num)

-- The required evasion at `ω = 1/2` is `1/6`.
example :
    (((1 : ℝ) - 1 / 2) / (1 / 2) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1)
      : ℝ) = 1 / 6 := by
  norm_num

-- The required evasion at the instance's own `ω = Ω = 1/4` is `ε = 1/2`.
example :
    (((1 : ℝ) - 1 / 4) / (1 / 4) * ((1 + (9 / 32) * 4 / (3 / 2)) / (1 + 1 / 2) - 1)
      : ℝ) = 1 / 2 := by
  norm_num

-- The `τ = 0` instance: `β = 1/2`, `S = 1/2`, `τ = 0`, `ε = 1/4`, `D = 2`,
-- `ρ = 1/16`, `Rw = 1/2`, `Ω = 1/2`.
theorem instanceB :
    ((1 / 16) * 2 / (1 / 2) : ℝ)
        = (1 + 0) * (1 + (1 / 4) * (1 / 2) / (1 - 1 / 2)) - 1
      ∧ ((0 : ℝ) < 1 / 2 →
        ((1 / 4 : ℝ)
            = (1 - 1 / 2) / (1 / 2) * ((1 + (1 / 16) * 2 / (1 / 2)) / (1 + 0) - 1))
        ∧ ((1 : ℝ) + 0
          = (1 + (1 / 16) * 2 / (1 / 2)) / (1 + (1 / 4) * (1 / 2) / (1 - 1 / 2)))
        ∧ ((0 : ℝ) < 1 / 16 →
          StrictAntiOn
            ((fun t : ℝ =>
              (1 - 1 / 2) / (1 / 2) * ((1 + (1 / 16) * 2 / (1 / 2)) / (1 + t) - 1)) :
              ℝ → ℝ)
            (Set.Ioi (-1))
          ∧ ((0 : ℝ) = 0
            → (1 / 4 : ℝ) = (1 - 1 / 2) * (1 / 16) * 2 / ((1 / 2) * (1 / 2)))
          ∧ ((1 / 4 : ℝ) = 0 → (0 : ℝ) = (1 / 16) * 2 / (1 / 2))
          ∧ ((1 / 4 : ℝ) ≤ 1
            ↔ ((1 : ℝ) - 1 / 2) * (1 + (1 / 16) * 2 / (1 / 2)) ≤ 1 + 0)
          ∧ (((1 : ℝ) + 0 < 1 + (1 / 16) * 2 / (1 / 2)) → StrictAntiOn
            ((fun ω : ℝ =>
              (1 - ω) / ω * ((1 + (1 / 16) * 2 / (1 / 2)) / (1 + 0) - 1)) :
              ℝ → ℝ)
            (Set.Ioo 0 1)))) :=
  growthAdvantage_decomposition (1 / 2) (1 / 2) 0 (1 / 4) 2 (1 / 16)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The closed form at `τ = 0` gives `ε = 1/4`.
theorem instanceB_closedTau :
    (1 / 4 : ℝ) = (1 - 1 / 2) * (1 / 16) * 2 / ((1 / 2) * (1 / 2)) :=
  ((instanceB.2 (by norm_num)).2.2 (by norm_num)).2.1 rfl

-- The right-hand side indeed evaluates to `1/4`.
example : ((1 : ℝ) - 1 / 2) * (1 / 16) * 2 / ((1 / 2) * (1 / 2))
    = 1 / 4 := by
  norm_num

-- The `ε = 0` instance: `β = 1/2`, `S = 1/2`, `τ = 1/4`, `ε = 0`, `D = 2`,
-- `ρ = 1/16`, `Rw = 1/2`, `Ω = 1/2`.
theorem instanceC :
    ((1 / 16) * 2 / (1 / 2) : ℝ)
        = (1 + 1 / 4) * (1 + 0 * (1 / 2) / (1 - 1 / 2)) - 1
      ∧ ((0 : ℝ) < 1 / 2 →
        ((0 : ℝ)
            = (1 - 1 / 2) / (1 / 2)
              * ((1 + (1 / 16) * 2 / (1 / 2)) / (1 + 1 / 4) - 1))
        ∧ ((1 : ℝ) + 1 / 4
          = (1 + (1 / 16) * 2 / (1 / 2)) / (1 + 0 * (1 / 2) / (1 - 1 / 2)))
        ∧ ((0 : ℝ) < 1 / 16 →
          StrictAntiOn
            ((fun t : ℝ =>
              (1 - 1 / 2) / (1 / 2) * ((1 + (1 / 16) * 2 / (1 / 2)) / (1 + t) - 1)) :
              ℝ → ℝ)
            (Set.Ioi (-1))
          ∧ ((1 / 4 : ℝ) = 0
            → (0 : ℝ) = (1 - 1 / 2) * (1 / 16) * 2 / ((1 / 2) * (1 / 2)))
          ∧ ((0 : ℝ) = 0 → (1 / 4 : ℝ) = (1 / 16) * 2 / (1 / 2))
          ∧ ((0 : ℝ) ≤ 1
            ↔ ((1 : ℝ) - 1 / 2) * (1 + (1 / 16) * 2 / (1 / 2)) ≤ 1 + 1 / 4)
          ∧ (((1 : ℝ) + 1 / 4 < 1 + (1 / 16) * 2 / (1 / 2)) → StrictAntiOn
            ((fun ω : ℝ =>
              (1 - ω) / ω * ((1 + (1 / 16) * 2 / (1 / 2)) / (1 + 1 / 4) - 1)) :
              ℝ → ℝ)
            (Set.Ioo 0 1)))) :=
  growthAdvantage_decomposition (1 / 2) (1 / 2) (1 / 4) 0 2 (1 / 16)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The closed form at `ε = 0` gives `τ = 1/4`.
theorem instanceC_closedEps : (1 / 4 : ℝ) = (1 / 16) * 2 / (1 / 2) :=
  ((instanceC.2 (by norm_num)).2.2 (by norm_num)).2.2.1 rfl

-- The right-hand side indeed evaluates to `1/4`.
example : ((1 / 16) * 2 / (1 / 2) : ℝ) = 1 / 4 := by norm_num

end DomainsTest.Biology.Epidemiology.GrowthAdvantageDecomposition
