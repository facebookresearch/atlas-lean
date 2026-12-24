/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.GeneralizedBregman
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul

/-!
# Tests for generalized Bregman distances

The absolute value and the square on `ℝ` exercise the four clauses of
`MetaMathlibExt.generalizedBregmanDistance_properties`.
-/

open MetaMathlibExt

namespace MathlibExtTest.GeneralizedBregman

/-- The absolute value on `ℝ`, with extended real values. -/
noncomputable def absR (x : ℝ) : EReal := ((|x| : ℝ) : EReal)

/-- The square on `ℝ`, with extended real values. -/
noncomputable def sqR (x : ℝ) : EReal := ((x ^ 2 : ℝ) : EReal)

theorem id_mem_absR : ContinuousLinearMap.id ℝ ℝ ∈ convexSubdifferential absR 1 := by
  rw [mem_convexSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y => ?_⟩
  rw [absR, absR, ← EReal.coe_add, EReal.coe_le_coe_iff, ContinuousLinearMap.id_apply, abs_one]
  linarith [le_abs_self y]

theorem neg_id_mem_absR : -ContinuousLinearMap.id ℝ ℝ ∈ convexSubdifferential absR (-1) := by
  rw [mem_convexSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y => ?_⟩
  rw [absR, absR, ← EReal.coe_add, EReal.coe_le_coe_iff, neg_apply,
    ContinuousLinearMap.id_apply, abs_neg, abs_one]
  linarith [neg_abs_le y]

/-- The distance from `1` to `-1` for the absolute value and the subgradient `id` at `1`. -/
example : generalizedBregmanDistance absR (-1) 1 ⟨_, id_mem_absR⟩ = 2 := by
  have h : |(-1 : ℝ)| - |(1 : ℝ)| - ((-1 : ℝ) - 1) = 2 := by norm_num
  rw [generalizedBregmanDistance_eq, absR, absR, ContinuousLinearMap.id_apply, ← EReal.coe_sub,
    ← EReal.coe_sub, h]
  norm_cast

/-- Clause (i): nonnegativity. -/
example (u : ℝ) : 0 ≤ generalizedBregmanDistance absR u 1 ⟨_, id_mem_absR⟩ :=
  ((generalizedBregmanDistance_properties absR).1 u 1 ⟨_, id_mem_absR⟩).1

/-- Clause (ii): the symmetric distance between `1` and `-1` is `4`. -/
example : generalizedBregmanDistance absR 1 (-1) ⟨_, neg_id_mem_absR⟩ +
    generalizedBregmanDistance absR (-1) 1 ⟨_, id_mem_absR⟩ = 4 := by
  rw [((generalizedBregmanDistance_properties absR).2.1 1 (-1) ⟨_, id_mem_absR⟩
    ⟨_, neg_id_mem_absR⟩).1]
  have h : (ContinuousLinearMap.id ℝ ℝ - -ContinuousLinearMap.id ℝ ℝ) ((1 : ℝ) - -1) = 4 := by
    simp only [sub_apply, neg_apply, ContinuousLinearMap.id_apply]
    norm_num
  rw [h]
  norm_cast

theorem sqR_ne_bot (x : ℝ) : sqR x ≠ ⊥ := EReal.coe_ne_bot _

theorem sqR_ne_top (x : ℝ) : sqR x ≠ ⊤ := EReal.coe_ne_top _

theorem hasLineDerivAt_sqR (v h : ℝ) :
    HasLineDerivAt ℝ (fun x => (sqR x).toReal) (((2 * v) • ContinuousLinearMap.id ℝ ℝ) h) v h := by
  unfold HasLineDerivAt
  have h1 : HasDerivAt (fun t : ℝ => v + t * h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h).const_add v
  have hf : (fun t : ℝ => (sqR (v + t • h)).toReal) = fun t => (v + t * h) ^ 2 := by
    funext t
    simp only [sqR, EReal.toReal_coe, smul_eq_mul]
  rw [hf]
  convert h1.pow 2 using 1
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, zero_mul, add_zero]
  norm_num

theorem subdiff_sqR (v : ℝ) :
    convexSubdifferential sqR v = {(2 * v) • ContinuousLinearMap.id ℝ ℝ} := by
  have hdom : {x : ℝ | sqR x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall sqR_ne_top
  refine (generalizedBregmanDistance_properties sqR).2.2.1 v _ sqR_ne_bot ?_ ?_
    (hasLineDerivAt_sqR v)
  · rw [hdom]
    simpa only [sqR, EReal.toReal_coe] using (even_two.convexOn_pow : ConvexOn ℝ Set.univ
      fun x : ℝ => x ^ 2)
  · rw [hdom, interior_univ]
    exact Set.mem_univ v

/-- Clause (iii): the subdifferential of the square at `v` is `{2 v id}`. -/
example (v : ℝ) : convexSubdifferential sqR v = {(2 * v) • ContinuousLinearMap.id ℝ ℝ} :=
  subdiff_sqR v

theorem two_mul_mem_sqR (v : ℝ) :
    (2 * v) • ContinuousLinearMap.id ℝ ℝ ∈ convexSubdifferential sqR v := by
  rw [subdiff_sqR]
  exact Set.mem_singleton _

/-- Clause (iv): for the square the distance is the smooth Bregman divergence. -/
example (u v : ℝ) :
    generalizedBregmanDistance sqR u v ⟨_, two_mul_mem_sqR v⟩ =
      ((MathlibExt.Analysis.Convex.MirrorDescent.bregman (fun x => (sqR x).toReal)
        (fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ) v u : ℝ) : EReal) :=
  (generalizedBregmanDistance_properties sqR).2.2.2 v ((2 * v) • ContinuousLinearMap.id ℝ ℝ)
    (two_mul_mem_sqR v) (fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ)
    (fun x => ⟨sqR_ne_bot x, sqR_ne_top x⟩) rfl u

end MathlibExtTest.GeneralizedBregman
