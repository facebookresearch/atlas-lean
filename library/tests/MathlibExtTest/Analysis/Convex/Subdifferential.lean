/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.Subdifferential
import Mathlib.Tactic.NormNum

open MetaMathlibExt

example (x : ℝ) : (0 : ℝ →L[ℝ] ℝ) ∈ convexSubdifferential (fun _ => 0) x := by
  simp [mem_convexSubdifferential_iff]

example (x : ℝ) : ContinuousLinearMap.id ℝ ℝ ∈
    convexSubdifferential (fun y : ℝ => (y : EReal)) x := by
  rw [mem_convexSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot x, EReal.coe_ne_top x, ?_⟩
  intro y
  change (x : EReal) + ((y - x : ℝ) : EReal) ≤ (y : EReal)
  rw [← EReal.coe_add, add_comm x, sub_add_cancel]

example : (0 : ℝ →L[ℝ] ℝ) ∉ convexSubdifferential (fun y : ℝ => (y : EReal)) 0 := by
  intro h
  have hneg := (mem_convexSubdifferential_iff.mp h).2.2 (-1)
  have hzero : (0 : EReal) ≤ ((-1 : ℝ) : EReal) := by simpa using hneg
  have : (0 : ℝ) ≤ -1 := EReal.coe_le_coe_iff.mp hzero
  norm_num at this

example (x : ℝ) : convexSubdifferential (fun _ => ⊤) x = ∅ := by
  ext g
  simp [mem_convexSubdifferential_iff]

example (x : ℝ) : convexSubdifferential (fun _ => ⊥) x = ∅ := by
  ext g
  simp [mem_convexSubdifferential_iff]

-- The indicator of the nonnegative half-line is finite at zero, with value +∞ outside.
example : -ContinuousLinearMap.id ℝ ℝ ∈
    convexSubdifferential (fun y : ℝ => if 0 ≤ y then (0 : EReal) else ⊤) 0 := by
  rw [mem_convexSubdifferential_iff]
  refine ⟨by simp, by simp, fun y => ?_⟩
  by_cases hy : 0 ≤ y <;> simp [hy]

example : ContinuousLinearMap.id ℝ ℝ ∉
    convexSubdifferential (fun y : ℝ => if 0 ≤ y then (0 : EReal) else ⊤) 0 := by
  intro h
  have h1 := (mem_convexSubdifferential_iff.mp h).2.2 1
  have hle : ((1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by simpa using h1
  have : (1 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp hle
  norm_num at this

-- The finite value at zero cannot have an affine lower bound if the function takes value −∞.
example : convexSubdifferential (fun y : ℝ => if y = 0 then (0 : EReal) else ⊥) 0 = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 := (mem_convexSubdifferential_iff.mp h).2.2 1
  simp at h1
