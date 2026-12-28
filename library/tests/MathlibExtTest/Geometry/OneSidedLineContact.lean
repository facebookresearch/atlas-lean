/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.OneSidedLineContact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Local contact, a crossing away from the point and uniqueness of the line -/

open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz
open scoped ContDiff RealInnerProductSpace

namespace MathlibExtTest.Geometry.OneSidedLineContact

private noncomputable def cubicArc (p v n : Plane) (t : ℝ) : Plane :=
  p + t • v + (t ^ 2 * (1 - t)) • n

-- The line supports the curve locally, but the curve crosses it within the smooth interval.
example (p v n : Plane) (hv : v ≠ 0) (hn : n ≠ 0) (hortho : ⟪n, v⟫ = 0) :
    {x : Plane | ⟪n, x⟫ = ⟪n, p⟫} = Set.range (fun c : ℝ => p + c • v) ∧
      ⟪n, cubicArc p v n 2⟫ < ⟪n, p⟫ := by
  have hγ : ContDiff ℝ ∞ (cubicArc p v n) := by
    unfold cubicArc
    fun_prop
  have h₀ : cubicArc p v n 0 = p := by simp [cubicArc]
  have hd : HasDerivAt (cubicArc p v n) v 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    have hb := (ht.fun_pow 2).fun_mul (ht.const_sub 1)
    simpa [cubicArc] using ((ht.smul_const v).const_add p).fun_add (hb.smul_const n)
  have hvel : velocity (cubicArc p v n) 0 = v := hd.deriv
  have hreg : velocity (cubicArc p v n) 0 ≠ 0 := by rwa [hvel]
  have hheight (t : ℝ) :
      ⟪n, cubicArc p v n t⟫ = ⟪n, p⟫ + t ^ 2 * (1 - t) * ⟪n, n⟫ := by
    simp [cubicArc, inner_add_right, inner_smul_right, hortho]
  have hside (t : ℝ) (ht : |t| < 1) :
      ⟪n, cubicArc p v n 0⟫ ≤ ⟪n, cubicArc p v n t⟫ := by
    rw [h₀, hheight]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (abs_lt.mp ht).2.le)) real_inner_self_nonneg)
  constructor
  · have h := PlaneCurve.supporting_line_eq_tangent (a := 3) (ε := 1) zero_lt_one
      (by norm_num) hγ.contDiffOn hreg hn (.inl hside)
    rw [h₀, hvel] at h
    exact h
  · rw [hheight]
    linarith [real_inner_self_pos.mpr hn]

-- Different witnesses for the side and radius give the same line, even at flat contact.
example {γ : ℝ → Plane} {a ε δ : ℝ} {m n : Plane}
    (hγ : ContDiffOn ℝ ∞ γ (Set.Ioo (-a) a)) (hv : velocity γ 0 ≠ 0)
    (hε : 0 < ε) (hεa : ε < a) (hδ : 0 < δ) (hδa : δ < a) (hm : m ≠ 0) (hn : n ≠ 0)
    (hl : ∀ t : ℝ, |t| < ε → ⟪m, γ 0⟫ ≤ ⟪m, γ t⟫)
    (hr : ∀ t : ℝ, |t| < δ → ⟪n, γ t⟫ ≤ ⟪n, γ 0⟫) :
    {x : Plane | ⟪m, x⟫ = ⟪m, γ 0⟫} = {x : Plane | ⟪n, x⟫ = ⟪n, γ 0⟫} :=
  (PlaneCurve.supporting_line_eq_tangent hε hεa hγ hv hm (.inl hl)).trans
    (PlaneCurve.supporting_line_eq_tangent hδ hδa hγ hv hn (.inr hr)).symm

end MathlibExtTest.Geometry.OneSidedLineContact
