/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.RandomTensorSoS
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum

/-! # Tests for tensor forms and the sphere relaxation -/

open RandomTensorSoS MvPolynomial

-- All ordered entries, including both off-diagonal entries of a matrix, are independent.
example : Fintype.card ((Fin 2 → Fin 2) → Bool) = 16 := by
  simp

example : signProbability 2 2 (fun _ => True) = 1 := by
  simp [signProbability]

-- A negative coordinate is feasible, and odd-order forms retain its sign at even degree.
example : (-1 : ℝ) ∈ sosValues (fun _ : Fin 3 → Fin 1 => (1 : ℝ)) (show 3 ≤ 4 by decide) := by
  have h := eval_mem_sosValues (fun _ : Fin 3 → Fin 1 => (1 : ℝ)) (show 3 ≤ 4 by decide)
    (fun _ => -1) (by simp)
  norm_num [form] at h
  exact h

-- For q = 4 this is x⁴ - 1, not x² - 1.
example : eval (fun _ => (2 : ℝ)) (sphereEquation 1 4) = 15 := by
  norm_num [sphereEquation]

-- At q = d = 2 the one-variable upper bound 1 uses just the equation multiplier -1.
example : HasCertificate (fun _ : Fin 2 → Fin 1 => (1 : ℝ)) 2 1 := by
  unfold HasCertificate
  apply ((MathlibExt.Logic.SumOfSquaresCertificateWanted.sum_of_squares_certificate
    1 1 0 (fun _ => sphereEquation 1 2) Fin.elim0).property 2 _).mpr
  refine ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun _ => -1, ?_,
    fun i => Fin.elim0 i, fun j => Fin.elim0 j, ?_⟩
  · simp [form, sphereEquation, sq]
  · intro i _
    simp [sphereEquation]
    exact (totalDegree_sub _ _).trans (by simp)
