/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ApparentCompetition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the apparent-competition model

* With carrying capacities `K₁ = 2`, `K₂ = 3`, unit conversion efficiencies and Holling type I
  capture rates `α₁ = 1`, `α₂ = 2`: `L₁ = 2`, `L₂ = 6`, so `θ₀ = max (1/2 · 2) (-1 · 6) = 1`.
  For `θ = 1`, `P₁ = (1, 0, 1/2)`; for `θ = 2`, `P* = (8/7, 3/7, 3/7)`, and the field vanishes
  at both, computed coordinate by coordinate.
* With equal capture rates `α₁ = α₂ = 1`, `θ₀ = 0`.
* At the predator-free state `(2, 3, 0)` the type I field vanishes.
* With `K₁ = 3`, `β₁ = γ₁ = h₁ = 1` and `θ = 1/2`, the Holling type II response at `K₁` is `3/4`
  and `Q₁ = (1, 0, 4/3)`; the field vanishes there.
* The field at a state off the equilibria is not zero: at `(1, 1, 1)` with the data of the first
  item, its first component is `1 · (1 - 1/2) - 1 · 1 = -1/2`.
* The hypotheses of the global stability theorems hold in examples. With the data of the first
  item: `E_uv = (2, 3, 0)` for `θ = 9 ≥ L = 8`, `P*` for `θ = 2` and `P₁` for `θ = θ₀ = 1`. For
  type II with `K₁ = 2`, `K₂ = 1`, `β₁ = β₂ = γ₁ = h₁ = 1`, `γ₂ = 2`, `h₂ = 1/4` and `θ = 1/2`:
  `Q₁ = (1, 0, 1)`, with `K₁ = 2 = λ₁ + u_{Q₁}` and `K₂ / f₂(K₂) = 3/4 < w_{Q₁} = 1`. For type II
  with `K₁ = K₂ = 2` and all other parameters `1`: the coexistence equilibrium `(1, 1, 1)`, with
  `Kᵢ = 2 = λᵢ + 1`.
-/

namespace DomainsTest.Biology.Ecology.ApparentCompetition

open Domains.Biology.Ecology.ApparentCompetition

example : hollingIThreshold 2 3 1 1 1 2 = 1 := by
  norm_num [hollingIThreshold, hollingI]

example : hollingIThreshold 2 3 1 1 1 1 = 0 := by
  norm_num [hollingIThreshold, hollingI]

example : hollingISemiCoexistence₁ 2 1 1 1 = ![1, 0, 1 / 2] := by
  norm_num [hollingISemiCoexistence₁, hollingI]

example : field 2 3 1 1 1 (hollingI 1) (hollingI 2) ![1, 0, 1 / 2] = 0 := by
  rw [field_vecCons]
  ext i
  fin_cases i <;> norm_num [hollingI]

example : hollingICoexistence 2 3 1 1 2 1 2 = ![8 / 7, 3 / 7, 3 / 7] := by
  norm_num [hollingICoexistence, hollingI]

example : field 2 3 1 1 2 (hollingI 1) (hollingI 2) ![8 / 7, 3 / 7, 3 / 7] = 0 := by
  rw [field_vecCons]
  ext i
  fin_cases i <;> norm_num [hollingI]

example : field 2 3 1 1 2 (hollingI 1) (hollingI 2) ![2, 3, 0] = 0 := by
  rw [field_vecCons]
  ext i
  fin_cases i <;> norm_num [hollingI]

example : hollingII 1 1 3 = 3 / 4 := by
  norm_num [hollingII]

example : hollingIISemiCoexistence₁ 3 1 (1 / 2) 1 1 = ![1, 0, 4 / 3] := by
  norm_num [hollingIISemiCoexistence₁, hollingII]

example : field 3 2 1 1 (1 / 2) (hollingII 1 1) (hollingII 1 1) ![1, 0, 4 / 3] = 0 := by
  rw [field_vecCons]
  ext i
  fin_cases i <;> norm_num [hollingII]

example : field 2 3 1 1 1 (hollingI 1) (hollingI 2) ![1, 1, 1] 0 = -1 / 2 := by
  rw [field_apply_zero]
  norm_num [hollingI]

example : IsGloballyAsymptoticallyStableOn 2 3 1 1 9 (hollingI 1) (hollingI 2)
    {x | ∀ i, 0 < x i} (predatorFreeEquilibrium 2 3) :=
  hollingI_isGloballyAsymptoticallyStableOn_predatorFree (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [hollingI])

example : IsGloballyAsymptoticallyStableOn 2 3 1 1 2 (hollingI 1) (hollingI 2)
    {x | ∀ i, 0 < x i} ![8 / 7, 3 / 7, 3 / 7] := by
  have h := hollingI_isGloballyAsymptoticallyStableOn_coexistence (K₁ := 2) (K₂ := 3) (β₁ := 1)
    (β₂ := 1) (θ := 2) (α₁ := 1) (α₂ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [hollingIThreshold, hollingI])
    (by norm_num [hollingI])
  rwa [show hollingICoexistence 2 3 1 1 2 1 2 = ![8 / 7, 3 / 7, 3 / 7] by
    norm_num [hollingICoexistence, hollingI]] at h

example : IsGloballyAsymptoticallyStableOn 2 3 1 1 1 (hollingI 1) (hollingI 2)
    {x | ∀ i, 0 < x i} ![1, 0, 1 / 2] := by
  have h := (hollingI_isGloballyAsymptoticallyStableOn_semiCoexistence (K₁ := 2) (K₂ := 3)
    (β₁ := 1) (β₂ := 1) (θ := 1) (α₁ := 1) (α₂ := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hollingIThreshold, hollingI])).1 (by norm_num)
  rwa [show hollingISemiCoexistence₁ 2 1 1 1 = ![1, 0, 1 / 2] by
    norm_num [hollingISemiCoexistence₁, hollingI]] at h

example : hollingIISemiCoexistence₁ 2 1 (1 / 2) 1 1 = ![1, 0, 1] := by
  norm_num [hollingIISemiCoexistence₁, hollingII]

example : IsGloballyAsymptoticallyStableOn 2 1 1 1 (1 / 2) (hollingII 1 1) (hollingII 2 (1 / 4))
    {x | (∀ i, 0 < x i) ∧
      (1 / hollingII 2 (1 / 4) 1 = hollingIISemiCoexistence₁ 2 1 (1 / 2) 1 1 2 → x 1 ≤ 1)}
    (hollingIISemiCoexistence₁ 2 1 (1 / 2) 1 1) :=
  hollingII_isGloballyAsymptoticallyStableOn_semiCoexistence₁ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [hollingII])
    (by norm_num [hollingIISemiCoexistence₁, hollingII])
    (by norm_num [hollingIISemiCoexistence₁, hollingII])

example : IsGloballyAsymptoticallyStableOn 2 2 1 1 1 (hollingII 1 1) (hollingII 1 1)
    {x | ∀ i, 0 < x i} ![1, 1, 1] :=
  hollingII_isGloballyAsymptoticallyStableOn_coexistence (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (by
      rw [field_vecCons]
      ext i
      fin_cases i <;> norm_num [hollingII])
    (by norm_num) (by norm_num)

end DomainsTest.Biology.Ecology.ApparentCompetition
