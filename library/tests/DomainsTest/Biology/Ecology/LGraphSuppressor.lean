/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LGraphSuppressor
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.LGraphSuppressor`

The fixation probability on `ℓ_6` at `r = 2` and `r = 1/3`, as exact rationals: the values agree
with an independent solution of the absorption equations of the full chain on the `2⁶` mutant sets
of `ℓ_6`, computed outside Lean. The comparison with the well-mixed population, `Φ_0(2) = 32/63`
and `Φ_0(1/3) = 1/364`, then follows numerically and from `lGraph_suppressor`, which also gives the
signs at `r = 3/2` for `ℓ_8` and at `r = 1/2` for `ℓ_10`. The ℓ-graphs are connected, and their
adjacency is checked at a few vertices of `ℓ_8`.
-/

namespace DomainsTest.Biology.Ecology.LGraphSuppressor

open Domains.Biology.Ecology Domains.Biology.Ecology.LGraphSuppressor
  WantedExt.Biology.Ecology.IsothermalTheoremWanted

example : BirthDeathMoran.fixationProb (lGraph 2) (fun _ => 2) (fun _ => 1) =
    290563457033894472128 / 573017130923792511951 := by
  rw [fixationProb_lGraphSix (by norm_num)]
  norm_num [lGraphSixNum, lGraphSixTable, lGraphSixNum_0_0_1_0, lGraphSixNum_0_0_0_1, lGraphSixDen]

example : BirthDeathMoran.fixationProb (lGraph 2) (fun _ => 1 / 3) (fun _ => 1) =
    1429997572006344493 / 508167762303233127276 := by
  rw [fixationProb_lGraphSix (by norm_num)]
  norm_num [lGraphSixNum, lGraphSixTable, lGraphSixNum_0_0_1_0, lGraphSixNum_0_0_0_1, lGraphSixDen]

-- The well-mixed values at `N = 6`.
example : moranFixation 2 6 = 32 / 63 := by norm_num [moranFixation]

example : moranFixation (1 / 3) 6 = 1 / 364 := by norm_num [moranFixation]

-- `290563457033894472128 / 573017130923792511951 ≈ 0.50708 < 32/63 ≈ 0.50794`.
example : (290563457033894472128 : ℝ) / 573017130923792511951 < 32 / 63 := by norm_num

-- `1429997572006344493 / 508167762303233127276 ≈ 0.0028140 > 1/364 ≈ 0.0027473`.
example : (1 : ℝ) / 364 < 1429997572006344493 / 508167762303233127276 := by norm_num

example : BirthDeathMoran.fixationProb (lGraph 2) (fun _ => 2) (fun _ => 1) < moranFixation 2 6 :=
  (lGraph_suppressor (Or.inl rfl) (by norm_num)).1 (by norm_num)

example : moranFixation (1 / 3) 6 < BirthDeathMoran.fixationProb (lGraph 2) (fun _ => 1 / 3)
    (fun _ => 1) :=
  (lGraph_suppressor (Or.inl rfl) (by norm_num)).2 (by norm_num)

example : BirthDeathMoran.fixationProb (lGraph 3) (fun _ => 3 / 2) (fun _ => 1) <
    moranFixation (3 / 2) 8 :=
  (lGraph_suppressor (Or.inr (Or.inl rfl)) (by norm_num)).1 (by norm_num)

example : moranFixation (1 / 2) 10 < BirthDeathMoran.fixationProb (lGraph 4) (fun _ => 1 / 2)
    (fun _ => 1) :=
  (lGraph_suppressor (Or.inr (Or.inr rfl)) (by norm_num)).2 (by norm_num)

-- The graphs are connected.
example : (lGraph 2).Connected := connected_lGraph (by norm_num)

-- `u_0` is adjacent to `u_1` and to the vertices of `H_0`, but not to those of `H_1`.
example : (lGraph 3).Adj (.inr 0) (.inr 1) := by decide

example : (lGraph 3).Adj (.inr 0) (.inl (0, 2)) := by decide

example : ¬(lGraph 3).Adj (.inr 0) (.inl (1, 2)) := by decide

end DomainsTest.Biology.Ecology.LGraphSuppressor
