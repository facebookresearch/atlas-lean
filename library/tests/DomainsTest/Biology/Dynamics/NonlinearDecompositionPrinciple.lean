/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.NonlinearDecompositionPrinciple
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Tests for `Domains.Biology.Dynamics.NonlinearDecompositionPrinciple`.

The one-compartment system with the input `z = 1` and the output `y = x²` (`q0 = x`), on the
storages `x > 0`: `ẋ = 1 - x²`.

* The hypotheses of `CompartmentalSystem` are satisfiable: the system is an instance.
* The solution `x ≡ 1` has the initial substorage `x̲(t) = e^{-t}` and the substorage
  `x(t) = 1 - e^{-t}` of the input, a solution of the decomposed system.
* The decomposition principle gives back `x ≡ 1`, and the initial substorage matrix is invertible.
* The subsystems of the unreduced problem cannot be reused for the reduced data (no input,
  `α = 0`): the initial subsystem is `1 / (1 + t)`, not `e^{-t}`.
-/

open Matrix Set
open Domains.Biology.Dynamics.NonlinearDecompositionPrinciple

namespace DomainsTest.Biology.Dynamics.NonlinearDecompositionPrinciple

private lemma isRegular_const (c : ℝ) :
    IsRegular (univ : Set ℝ) {x : State 1 | 0 < x 0} (fun _ _ => c) :=
  ⟨continuousOn_const, fun _ _ _ _ => ⟨1, one_pos, 1, one_pos, 0, fun _ _ _ =>
    (LipschitzWith.const c).lipschitzOnWith⟩⟩

private lemma isRegular_coord :
    IsRegular (univ : Set ℝ) {x : State 1 | 0 < x 0} (fun _ x => x 0) :=
  ⟨by fun_prop, fun _ _ _ _ => ⟨1, one_pos, 1, one_pos, 1, fun _ _ _ =>
    (LipschitzWith.eval (0 : Fin 1)).lipschitzOnWith⟩⟩

/-- The one-compartment system `ẋ = 1 - x²` on `x > 0`: no internal flow, the output intensity
`q0 = x` and the input `z = 1`. -/
private noncomputable def sys : CompartmentalSystem 1 where
  I := univ
  Ω := {x | 0 < x 0}
  q _ _ _ _ := 0
  q0 _ _ x := x 0
  z _ _ _ := 1
  isOpen_I := isOpen_univ
  ordConnected_I := ordConnected_univ
  isOpen_Ω := isOpen_lt continuous_const (continuous_apply 0)
  isPreconnected_Ω :=
    (convex_halfSpace_gt (f := fun x : State 1 => x 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      0).isPreconnected
  q_regular _ _ := isRegular_const 0
  q0_regular _ := isRegular_coord
  z_regular _ := isRegular_const 1
  q_nonneg _ _ _ _ _ _ := by simp
  q0_nonneg _ _ x _ j := by rw [Fin.fin_one_eq_zero j]; exact mul_self_nonneg _
  z_nonneg _ _ _ _ _ := zero_le_one

private lemma flowMatrix_sys (t : ℝ) (x : State 1) :
    flowMatrix sys t x = Matrix.of fun _ _ => -x 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [flowMatrix, sys]

private lemma flowMatrix_mulVec (t : ℝ) (x v : State 1) :
    flowMatrix sys t x *ᵥ v = fun _ => -x 0 * v 0 := by
  ext i
  simp [flowMatrix_sys, Matrix.mulVec, dotProduct]

/-- The substorage `x(t) = 1 - e^{-t}` of the external input. -/
private noncomputable def Y1 : Fin 1 → ℝ → State 1 := fun _ t _ => 1 - Real.exp (-t)

/-- The initial substorage `x̲(t) = e^{-t}`. -/
private noncomputable def W1 : Fin 1 → ℝ → State 1 := fun _ t _ => Real.exp (-t)

private lemma total_Y1_W1 (t : ℝ) : total Y1 W1 t = fun _ => 1 := by
  ext i
  simp [total, Y1, W1]

/-- `(1 - e^{-t}, e^{-t})` solves the decomposed system of `ẋ = 1 - x²`, `x(0) = 1`. -/
private lemma decomposed_Y1_W1 : IsDecomposedSolution sys 1 1 0 (fun _ => 1) univ Y1 W1 := by
  refine ⟨subset_univ _, mem_univ _, fun k => ?_, fun k => ?_, fun t _ => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩
  · ext i
    simp [Y1]
  · fin_cases k
    ext i
    fin_cases i
    simp [W1]
  · simp [total_Y1_W1, sys]
  · rw [total_Y1_W1, flowMatrix_mulVec]
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases k
    fin_cases i
    have h := ((hasDerivAt_neg t).exp).const_sub 1
    refine h.congr_deriv ?_
    simp [Y1, sys]
  · rw [total_Y1_W1, flowMatrix_mulVec]
    refine hasDerivAt_pi.2 fun i => ?_
    have h := (hasDerivAt_neg t).exp
    refine h.congr_deriv ?_
    simp [W1]

/-- The decomposition principle gives back the solution `x ≡ 1` of `ẋ = 1 - x²`. -/
example : IsSolution sys 1 0 (fun i => 1 * (fun _ => 1) i) univ (total Y1 W1) :=
  total_isSolution decomposed_Y1_W1

/-- The decomposition principle with the sources switched on (`α = β = 1`): the sum of the
substorages `x + x̲` solves the system. -/
example : IsSolution sys 1 0 (fun i => 1 * (fun _ => 1) i) univ
    (fun t => ∑ k, ((1 : Fin 1 → ℝ) k • Y1 k t + (1 : Fin 1 → ℝ) k • W1 k t)) :=
  decomposition_principle decomposed_Y1_W1 isOpen_univ ordConnected_univ (fun _ => Or.inr rfl)
    (fun _ => Or.inr rfl)

/-- The initial substorage matrix `(e^{-t})` is invertible. -/
example (t : ℝ) : (Matrix.of fun (i k : Fin 1) => W1 k t i).det ≠ 0 :=
  det_initialSubstorage_ne_zero decomposed_Y1_W1 ordConnected_univ (fun _ => one_ne_zero)
    (mem_univ t)

/-- The constant `x ≡ 1` solves `ẋ = 1 - x²`. -/
private lemma const_solution : IsSolution sys 1 0 (fun _ => 1) univ (fun _ _ => 1) := by
  refine ⟨subset_univ _, mem_univ _, rfl, fun t _ => ⟨by simp [sys], ?_⟩⟩
  have : vfield sys 1 t (fun _ => 1) = 0 := by
    ext i
    rw [vfield, Pi.add_apply, flowMatrix_mulVec]
    fin_cases i
    simp [sys]
  rw [this]
  exact hasDerivAt_const _ _

/-- By the uniqueness for the original system, the solution `x ≡ 1` is the total storage
`x + x̲` of the decomposed solution. -/
example : ∀ t ∈ (univ : Set ℝ), (fun _ _ => (1 : ℝ)) t = total Y1 W1 t :=
  solution_eq_total isOpen_univ ordConnected_univ const_solution decomposed_Y1_W1

/-- The uniqueness for the decomposed system: the solution `(x, x̲)` is the only one. -/
example (Y W : Fin 1 → ℝ → State 1) (h : IsDecomposedSolution sys 1 1 0 (fun _ => 1) univ Y W) :
    ∀ t ∈ (univ : Set ℝ) ∩ univ, ∀ k, Y k t = Y1 k t ∧ W k t = W1 k t :=
  decomposedSolution_unique isOpen_univ isOpen_univ ordConnected_univ ordConnected_univ
    decomposed_Y1_W1 h

/-- The initial substorage `1 / (1 + t)` of the problem without input. -/
private noncomputable def W2 : Fin 1 → ℝ → State 1 := fun _ t _ => 1 / (1 + t)

private lemma total_zero_W2 (t : ℝ) : total (fun _ _ => 0) W2 t = fun _ => 1 / (1 + t) := by
  ext i
  simp [total, W2]

/-- With the reduced data `α = 0` (no input) and `β = 1`, the decomposed system has the solution
`(0, 1 / (1 + t))` on `t > -1`: the subsystems of the unreduced problem cannot be reused. -/
private lemma decomposed_W2 :
    IsDecomposedSolution sys 0 1 0 (fun _ => 1) (Ioi (-1)) (fun _ _ => 0) W2 := by
  refine ⟨subset_univ _, by simp, fun k => rfl, fun k => ?_, fun t ht => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩
  · fin_cases k
    ext i
    fin_cases i
    simp [W2]
  · have : 0 < 1 + t := by have := mem_Ioi.1 ht; linarith
    simp [total_zero_W2, sys, this]
  · simp
    exact hasDerivAt_const _ _
  · have ht0 : 0 < 1 + t := by have := mem_Ioi.1 ht; linarith
    rw [total_zero_W2, flowMatrix_mulVec]
    refine hasDerivAt_pi.2 fun i => ?_
    have h := HasDerivAt.inv ((hasDerivAt_id t).const_add 1) ht0.ne'
    simp only [W2, one_div]
    refine (h : HasDerivAt (fun x : ℝ => (1 + x)⁻¹) _ t).congr_deriv ?_
    simp only [id]
    field_simp

/-- The decomposition principle for the reduced data gives the solution `1 / (1 + t)` of the problem
without input, `ẋ = -x²`, `x(0) = 1`. -/
example : IsSolution sys 0 0 (fun i => 1 * (fun _ => 1) i) (Ioi (-1)) (total (fun _ _ => 0) W2) :=
  total_isSolution decomposed_W2

/-- The initial substorage of the problem without input differs from that of the full problem. -/
example : ∃ t ∈ univ ∩ Ioi (-1 : ℝ), W1 0 t ≠ W2 0 t := by
  refine ⟨1, ⟨mem_univ _, by norm_num⟩, fun h => ?_⟩
  have h0 := congrFun h 0
  simp only [W1, W2] at h0
  have h1 : Real.exp (-1) = 1 / 2 := by rw [h0]; norm_num
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  rw [Real.exp_neg] at h1
  have h3 : Real.exp 1 = 2 := by
    have := congrArg (·⁻¹) h1
    simpa using this
  linarith

/-- Without the regularity hypotheses the solution is not unique: `ẋ = √x`, `x(0) = 0` has the
solutions `0` and `t² / 4` (here on `t > 0`; both vanish at `0`). -/
example (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ 2 / 4) (Real.sqrt (t ^ 2 / 4)) t ∧
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) (Real.sqrt 0) t := by
  refine ⟨?_, by simpa using hasDerivAt_const t (0 : ℝ)⟩
  have h : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (2 * t / 4) t := by
    simpa using ((hasDerivAt_pow 2 t).div_const 4)
  refine h.congr_deriv ?_
  rw [show t ^ 2 / 4 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

end DomainsTest.Biology.Dynamics.NonlinearDecompositionPrinciple
