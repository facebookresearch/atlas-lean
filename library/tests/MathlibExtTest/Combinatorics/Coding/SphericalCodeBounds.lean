/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SphericalCodeBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

open Module SphericalCode

-- The coordinate axes, with both signs, attain the dimension bound for every dimension.
private noncomputable def vertex {n : ℕ} (j : Fin n × Bool) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j.1 (if j.2 then 1 else -1)

private theorem vertex_ne {n : ℕ} (j : Fin n × Bool) : vertex j ≠ 0 := by
  rintro h
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j.1) h
  rcases j with ⟨j,b⟩
  cases b <;> simp [vertex] at hi

private theorem pairwise_vertex (n : ℕ) :
    Pairwise (fun i j : Fin n × Bool ↦ inner ℝ (vertex i) (vertex j) ≤ 0) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ hne
  by_cases e : i = j
  · subst j
    cases b <;> cases c <;> simp_all [vertex, EuclideanSpace.inner_single_left]
  · cases b <;> cases c <;> simp [vertex, EuclideanSpace.inner_single_left, e]

example (n : ℕ) : Fintype.card (Fin n × Bool) = 2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  apply le_antisymm (card_le_two_mul_finrank vertex vertex_ne (pairwise_vertex n))
  simp [Nat.mul_comm]

-- The zero hypothesis cannot be dropped, even for a family of three distinct real points.
example : ∃ v : Fin 3 → ℝ, Function.Injective v ∧
    (Pairwise fun i j ↦ inner ℝ (v i) (v j) ≤ 0) ∧ 2 * finrank ℝ ℝ < Fintype.card (Fin 3) := by
  let v : Fin 3 → ℝ := ![-1,0,1]
  refine ⟨v, ?_, ?_, by simp⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [v] at *
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [v, Real.inner_apply] at *

-- The antipodal pair also attains the negative-margin bound for ε=1.
example : (Fintype.card Bool : ℝ) = 1 + 1/(1 : ℝ) := by
  let v : Bool → ℝ := fun b ↦ if b then 1 else -1
  apply le_antisymm _ (by norm_num)
  apply card_le_one_add_inv v (by norm_num)
  · intro b; cases b <;> norm_num [v]
  · intro i j hij; cases i <;> cases j <;> norm_num [v, Real.inner_apply] at *
