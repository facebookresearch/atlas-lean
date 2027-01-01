/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PostInvasionLotkaVolterra
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Tests for the clustered fitness approximation and the role of pooling. -/

open Set
open scoped ContDiff

noncomputable section

namespace Biology.TraitSubstitution

-- A nonlinear rule: square the first moment, not the individual densities.
private def quadratic : Fitness (Icc 0 1) where
  eval ι _ _ s x := (∑ i, x i * s i) ^ 2
  smooth := by intros; fun_prop
  congr := by
    intro ι κ _ _ z s x r y _ _ _ _ _ he
    exact congrArg (· ^ 2) (he id)

/-- Complete transfer to a previously absent copy leaves zero error, even for a nonlinear
rule and a density displacement of size one in each coordinate. -/
example (i : Fin 2) : remainder quadratic ![1, 1] ![1, 0] ![0, 1] i = 0 := by
  let p : Fin 2 → Unit := fun _ ↦ ()
  have hm : totals p ![0, 1] = totals p ![1, 0] := by
    ext j
    simp [totals, p, Fin.sum_univ_two]
  obtain ⟨_, _, h⟩ := postInvasionLotkaVolterra quadratic isCompact_Icc p 1 1 1
    zero_lt_one zero_lt_one
  have h' := h 0 le_rfl ![1, 1] (fun _ ↦ 1) (by intro j; fin_cases j <;> simp)
    (by simp) (by intro j; fin_cases j <;> simp) ![1, 0] ![0, 1]
    (by constructor <;> intro j <;> fin_cases j <;> simp)
    (by constructor <;> intro j <;> fin_cases j <;> simp) (by simp [hm]) i
  simpa using h'.2.1

/-- Subtracting the sum of squares is smooth and symmetric in the densities but fails to
pool equal traits: two unit weights and one weight of two give different values. -/
example (c : ℝ) (ι : Type) [Fintype ι] :
    ContDiff ℝ ∞ (fun x : ι → ℝ ↦ c - ∑ i, x i ^ 2) ∧
    (∀ (e : Equiv.Perm ι) (x : ι → ℝ), c - ∑ i, x (e i) ^ 2 = c - ∑ i, x i ^ 2) ∧
    c - (∑ _ : Fin 2, (1 : ℝ) ^ 2) ≠ c - (∑ _ : Fin 1, (2 : ℝ) ^ 2) := by
  refine ⟨by fun_prop, fun e x ↦ congrArg (c - ·) (Equiv.sum_comp e fun i ↦ x i ^ 2), ?_⟩
  norm_num

end Biology.TraitSubstitution
