/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.IntervalFormalAdjoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv

/-! Tests of the differentiated products, conjugation and interval convention. -/

open Complex SecondOrderODE Set
open scoped ComplexConjugate

-- Both factors are linear, so only the mixed term of the second derivative survives.
example (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    formalAdjoint ofReal (fun _ => 0) (fun _ => 0) ofReal x = 2 := by
  have hd (t : ℝ) : HasDerivAt ofReal 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h : EqOn (derivWithin (fun t : ℝ => (t : ℂ) * t) (Icc 0 1))
      (fun t : ℝ => (t : ℂ) + t) (Icc 0 1) := by
    intro t ht
    simpa using ((hd t).fun_mul (hd t)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  simp [formalAdjoint, iteratedDerivWithin_succ]
  rw [derivWithin_congr h (h hx)]
  simpa [one_add_one_eq_two] using ((hd x).fun_add (hd x)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)

-- For b(t) = it and v = 1, the minus sign cancels the sign from conjugation.
example :
    formalAdjoint (fun _ => 0) (fun t => (t : ℂ) * I) (fun _ => 0) (fun _ => 1) 0 = I := by
  have hd : HasDerivAt ofReal 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have h := (hd.mul_const (-I)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))
  simp [formalAdjoint, -mul_neg, h]

example (v : ℝ → ℂ) (x : ℝ) :
    formalAdjoint (fun _ => 0) (fun _ => 0) (fun _ => I) v x = -I * v x := by
  simp [formalAdjoint]

example (a b c v : ℝ → ℂ) (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) :
    formalAdjoint a b c v x = conj (c x) * v x := by
  have h : x ∉ closure (Icc (0 : ℝ) 1) := by rwa [isClosed_Icc.closure_eq]
  simp [formalAdjoint, iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure h]
