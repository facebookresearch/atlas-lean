/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StochasticChoice.AttributeRule
import DomainsTest.Economics.StochasticChoice.LuceRule
import Mathlib.Tactic

/-!
# Tests for attribute rules

* Three options of values $3$, $2$ and $1$: the share rule of these values is a Luce rule, hence an
  attribute rule, represented by the system with one attribute for each option.
* In that system the menu of the first two options has the intensity $1$ of the first attribute
  and $0$ of the third, and the representation gives the probability $3/5$ of choosing the first
  option from it.

The rule is explicit, so every hypothesis of the theorems is proved; no hypothesis is assumed.
-/

namespace DomainsTest.Economics.StochasticChoice.AttributeRule

open Domains.Economics.StochasticChoice Finset

-- The values of three options.
private def v : Fin 3 → ℝ := ![3, 2, 1]

private theorem v_pos (s : Fin 3) : 0 < v s := by
  fin_cases s <;> norm_num [v]

-- The share rule of these values: the value of `B ∩ A` over the value of `A`.
private noncomputable def share (B A : Finset (Fin 3)) : ℝ :=
  LuceRule.luceRule v B A

-- The values represent the share rule as a Luce rule.
private theorem share_luce : LuceRepresents v share :=
  LuceRule.luceRepresents_luceRule v

-- The share rule is an attribute rule.
example : IsAttributeRule share :=
  isAttributeRule_of_isLuceRule ⟨v, v_pos, share_luce⟩

-- Its system with one attribute for each option is simple.
example : IsSimpleIntensity (fun x s : Fin 3 => if x = s then 1 else 0) :=
  (luce_attributeSystem v_pos share_luce).2.1

-- In the menu of the first two options the first attribute has intensity `1`, the third `0`.
example : intensity (fun x s : Fin 3 => if x = s then 1 else 0) 0 {0, 1} = 1 ∧
    intensity (fun x s : Fin 3 => if x = s then 1 else 0) 2 {0, 1} = 0 := by
  constructor <;> decide

-- The representation gives the probability `3/5` of choosing the first option from the first two.
example : ∑ᶠ x ∈ {x | 0 < intensity (fun x s : Fin 3 => if x = s then 1 else 0) x {0, 1}},
    v x / (∑ᶠ y ∈ {y | 0 < intensity (fun x s : Fin 3 => if x = s then 1 else 0) y {0, 1}}, v y) *
      (((if x = 0 then 1 else 0 : ℕ) : ℝ) /
        intensity (fun x s : Fin 3 => if x = s then 1 else 0) x {0, 1}) = 3 / 5 := by
  rw [← (luce_attributeSystem v_pos share_luce).2.2 {0, 1} 0 (by decide)]
  simp [share, LuceRule.luceRule, v]
  norm_num

end DomainsTest.Economics.StochasticChoice.AttributeRule
