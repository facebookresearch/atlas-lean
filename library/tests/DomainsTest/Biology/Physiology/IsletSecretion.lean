/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.IsletSecretion
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.Physiology.IsletSecretion

open scoped NNReal
open Domains.Biology.Physiology.IsletSecretion
open MathlibExt.Biology.Dynamics.GoldbeterKoshland (hill)

-- Zero insulin leaves the entire alpha-cell signal, including its background, intact.
example (p : Params) (xgB xgA xG : ℝ≥0) :
    ((secretion p xgB xgA xG 0).2 : ℝ) = p.mG * hill p.G.n p.G.h (xgA + p.XA₀) := by
  simp [secretion, hill, Real.zero_rpow p.IA.n_pos.ne']

private def unitHill : HillParams := ⟨1, 1, one_pos, one_pos⟩

private def params : Params where
  GB := unitHill
  gB := unitHill
  IA := ⟨3, 1, by norm_num, one_pos⟩
  I := unitHill
  G := unitHill
  XB₀ := 2
  XA₀ := 1
  mGB := 4
  mg := 1
  mI := 5
  mG := 8
  XB₀_pos := by norm_num
  XA₀_pos := one_pos
  mGB_pos := by norm_num
  mg_mem := ⟨zero_le_one, le_rfl⟩
  mI_pos := by norm_num
  mG_pos := by norm_num

-- Unequal glucose signals, full glucose inhibition fraction and nonzero hormone inputs.
example : ((secretion params 1 3 1 1).1 : ℝ) = 4 ∧ ((secretion params 1 3 1 1).2 : ℝ) = 6 := by
  norm_num [secretion, params, unitHill, hill]

example : ((secretion params 0 0 0 0).1 : ℝ) = 10 / 3 ∧
    ((secretion params 0 0 0 0).2 : ℝ) = 4 := by
  rw [(secretion_zero params).1, (secretion_zero params).2]
  norm_num [params, unitHill, hill]

end DomainsTest.Biology.Physiology.IsletSecretion
