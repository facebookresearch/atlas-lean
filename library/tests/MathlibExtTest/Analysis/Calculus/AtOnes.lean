/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.AtOnes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Tests of linearization on square and rectangular arrays. -/

open AtOnes MvPolynomial MathlibExt.AlgebraicGeometry.AffineTangent

-- Apply both the kernel inclusion and the three-coordinate formula to a nonempty family.
example (x : Entries 2 2 → ℝ)
    (hx : x ∈ tangent {X (0, 0) * X (1, 1) - X (0, 1)}) :
    x (0, 0) + x (1, 1) - x (0, 1) = 0 := by
  let p : MvPolynomial (Entries 2 2) ℝ := X (0, 0) * X (1, 1) - X (0, 1)
  have hp : 1 ≤ p.totalDegree := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    have hc := totalDegree_eq_zero_iff_eq_C.mp h
    have he := congrArg (eval 1) hc
    have he' := congrArg (eval (Pi.single (0, 1) 1)) hc
    simp [p] at he
    simp [p, ← he] at he'
  obtain ⟨hle, _, hex⟩ := result {p} (by simpa using hp) (by simp [locus, p])
  rw [← hex]
  simpa [p, Submodule.mem_iInf, LinearMap.mem_ker] using hle hx

-- A rectangular array has a genuine nonzero velocity at the all-ones point.
example : (1 : Entries 1 2 → ℝ) ∈ tangent {X (0, 0) - X (0, 1)} := by
  refine Submodule.subset_span ⟨fun t _ ↦ 1 + t, ?_, ?_, ?_, ?_⟩
  · exact contDiff_pi.mpr fun _ ↦ contDiff_const.add contDiff_id
  · simp [locus]
  · ext
    simp
  · exact hasDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id' (0 : ℝ)).const_add 1

-- The constant term disappears, while the repeated factor contributes three times.
example (x : Entries 1 2 → ℝ) : lin (X (0, 1) ^ 3 - C 1) x = 3 * x (0, 1) := by
  simp [lin, differential_apply, pderiv_X, Pi.single_apply, apply_ite (eval _), mul_ite,
    ite_mul]

-- A squared equation can have zero differential while still fixing a coordinate of every path.
example (i : Entries 1 2) :
    let p : MvPolynomial (Entries 1 2) ℝ := (X i - 1) ^ 2
    lin p 1 = 0 ∧ (1 : Entries 1 2 → ℝ) ∉ tangent {p} := by
  intro p
  refine ⟨by simp [p, lin, sq, differential_mul], ?_⟩
  have hle : tangent {p} ≤ LinearMap.ker (LinearMap.proj (R := ℝ) i) := by
    apply Submodule.span_le.mpr
    rintro v ⟨f, _, path, _, hd⟩
    have e : (fun t ↦ f t i) = fun _ ↦ 1 := by
      funext t
      simpa [p, sub_eq_zero] using path t p rfl
    have h := hasDerivAt_pi.mp hd i
    rw [e] at h
    exact LinearMap.mem_ker.mpr (h.unique (hasDerivAt_const _ _))
  exact fun hx ↦ one_ne_zero (LinearMap.mem_ker.mp (hle hx))
