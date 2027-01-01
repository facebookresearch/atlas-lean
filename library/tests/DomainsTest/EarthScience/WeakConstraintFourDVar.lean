/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.WeakConstraintFourDVar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

open Matrix
open MathlibExt.EarthScience.StrongConstraintFourDVarWanted

private noncomputable def unitCost (K : ℕ) :=
  weakConstraintFourDVarCost 1 K (fun _ ↦ 1) 1 (fun _ ↦ 1) (fun _ ↦ 1)
    0 (fun _ _ ↦ 4) (fun _ x ↦ x) (fun _ x ↦ x)
    .one (fun _ ↦ .one) (fun _ ↦ .one)

-- One observation and no transitions.
example : ((unitCost 0).val (fun _ _ ↦ 1) : ℝ) = 5 := by
  rw [(unitCost 0).property]
  norm_num [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply]

-- Two observations and a nonzero model residual between successive states.
example : ((unitCost 1).val (fun k _ ↦ (k.val : ℝ) + 1) : ℝ) = 15 / 2 := by
  rw [(unitCost 1).property, Fin.sum_univ_two]
  norm_num [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply]
