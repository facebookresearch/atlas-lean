/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WidthRatioAgreementPlateau
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

open MeasureTheory intervalIntegral

-- With widths 1 and s, the acceptable horizontal slice at height y is
-- [y/k, min(s,k*y)]. Integrate the two affine pieces, not the inverse formula.
example (s k : ℝ) (ps : 1<s) (pk : 1<k) :
    let c := min 1 (s/k)
    let agree := ((∫ y in (0:ℝ)..c, (k-1/k)*y) +
      (∫ y in c..1, (-1/k)*y+s))/s
    2*k*((1-1/k)-agree)=
      (if s≤k then (s-1)^2 else (k-1)*(2*s-k-1))/s := by
  intro c agree; let A := fun (m b t : ℝ) => m*t^2/2+b*t
  have p := zero_lt_one.trans pk; have q := zero_lt_one.trans ps
  have area (m b a t : ℝ) : (∫ y in a..t,m*y+b)=A m b t-A m b a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _; dsimp only [A]
      convert (((hasDerivAt_const x m).mul ((hasDerivAt_id x).pow 2)).div_const 2).add
        ((hasDerivAt_const x b).mul (hasDerivAt_id x)) using 1 <;> first | rfl | (dsimp; ring)
    · exact (by fun_prop : Continuous (fun y : ℝ => m*y+b)).intervalIntegrable ..
  have left := area (k-1/k) 0 0 c; simp only [add_zero] at left
  dsimp only [agree]; rw [left,area]; dsimp only [A,c]; split_ifs with low
  · rw [min_eq_right ((div_le_one p).mpr low)]; field_simp [p.ne',q.ne']; ring
  · rw [min_eq_left ((one_le_div p).mpr (le_of_not_ge low))]; field_simp [p.ne',q.ne']; ring
