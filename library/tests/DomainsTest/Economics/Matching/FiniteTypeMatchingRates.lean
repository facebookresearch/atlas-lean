/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.FiniteTypeMatchingRates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for finite-type matching

The two-type model has unequal meeting rates in opposite directions at an unequal population
split. The two flows agree. Type 1 changes to type 0 at rate 3, including meetings within
type 1. At the all-type-0 population, left multiplication by the population row gives zero.
The path jumps between the two vertices at zero, so only its right derivative exists there.

The negative examples separate balanced flows from symmetric rates, check spontaneous rates
before aggregation and test the matrix away from the observed path. The final example
recovers the diagonal and initial velocity from arbitrary admissible inputs.
-/

open Convexity Domains.Economics.Matching

-- Meeting a type-l partner has rate pₗ. A type-0 agent adopts the partner's type,
-- while a type-1 agent switches to 0 after any meeting and also spontaneously at rate 2.
example :
    let e (i : Fin 2) : StdSimplex ℝ (Fin 2) := StdSimplex.single i
    let η (k r : Fin 2) : ℝ := if k = r then -1 else if k = 0 then 0 else 2
    let ν (k l : Fin 2) := e (if k = 0 then l else 0)
    let R (p : StdSimplex ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-p.weights 1, p.weights 1; 3, -3]
    let x (t : ℝ) := if 0 ≤ t then e 0 else e 1
    IsFiniteTypeMatchingPath (e 0) η (fun _ l p => p.weights l) ν R x := by
  intro e η ν R x
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k r hkr
    fin_cases k <;> fin_cases r <;> norm_num at hkr <;> norm_num [η]
  · intro k l
    refine ⟨StdSimplex.continuous_weights_apply ℝ l, fun p => p.nonneg l,
      fun p => mul_comm (p.weights k) (p.weights l), 2, by norm_num, ?_⟩
    intro p q
    let z (u : StdSimplex ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i => u.weights i)
    have bound (i : Fin 2) : |p.weights i - q.weights i| ≤ dist (z p) (z q) := by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le (z p) (z q) i
    calc
      |p.weights k * p.weights l - q.weights k * q.weights l| ≤
          |p.weights k * p.weights l - p.weights k * q.weights l| +
          |p.weights k * q.weights l - q.weights k * q.weights l| :=
        abs_sub_le _ _ _
      _ ≤ dist (z p) (z q) + dist (z p) (z q) := by
        rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (p.nonneg k),
          abs_of_nonneg (q.nonneg l)]
        exact add_le_add
          ((mul_le_of_le_one_left (abs_nonneg _) (p.weights_apply_le_one k)).trans (bound l))
          ((mul_le_of_le_one_right (abs_nonneg _) (q.weights_apply_le_one l)).trans (bound k))
      _ = 2 * dist (z p) (z q) := (two_mul _).symm
  · intro p
    constructor
    · constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [R]
      · intro i
        fin_cases i <;> norm_num [R, Fin.sum_univ_two]
    · intro k r hkr
      fin_cases k <;> fin_cases r <;>
        norm_num at hkr <;>
          norm_num [R, η, ν, e, Fin.sum_univ_two, Finsupp.single_apply]
  · simp [x]
  · intro t ht
    have hrow : Matrix.vecMul (fun i => (x t).weights i) (R (x t)) = 0 := by
      funext i
      fin_cases i <;>
        norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, x, ht, e, R, Finsupp.single_apply]
    have hc : HasDerivWithinAt (fun _ : ℝ => fun i => (e 0).weights i) 0 (Set.Ici 0) t :=
      hasDerivWithinAt_const _ _ _
    refine (hc.congr_deriv hrow.symm).congr_of_mem ?_ ht
    intro u hu
    simp [x, show 0 ≤ u from hu]

-- Constant unit rates are symmetric, but the two cross-type flows differ at the first vertex.
example (p₀ : StdSimplex ℝ (Fin 2)) (η : Fin 2 → Fin 2 → ℝ)
    (ν : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
    (R : StdSimplex ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ → StdSimplex ℝ (Fin 2)) :
    ¬ IsFiniteTypeMatchingPath p₀ η (fun _ _ _ => 1) ν R x := by
  intro h
  have hb := (h.2.2.1 0 1).2.2.1 (StdSimplex.single 0)
  norm_num [Finsupp.single_apply] at hb

-- A same-type meeting contributes 1 to the 1-to-0 rate. Even if the net matrix is zero,
-- a spontaneous rate of −1 is inadmissible.
example :
    let p : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    ¬ IsFiniteTypeMatchingPath p (fun k r => if k = 1 ∧ r = 0 then -1 else 0)
      (fun k l _ => if k = 1 ∧ l = 1 then 1 else 0)
      (fun _ _ => p) (fun _ => 0) (fun _ => p) := by
  intro p h
  have hη := h.2.1 1 0 (by decide)
  norm_num at hη

-- Zero is the correct matrix along this path, but at the second vertex the 0-to-1 rate is 1.
example :
    let e (i : Fin 2) : StdSimplex ℝ (Fin 2) := StdSimplex.single i
    ¬ IsFiniteTypeMatchingPath (e 0) (fun _ _ => 0) (fun _ l p => p.weights l)
      (fun k l => e (if k = 0 then l else 1)) (fun _ => 0) (fun _ => e 0) := by
  intro e h
  have hr := (h.2.2.2.1 (e 1)).2 0 1 (by decide)
  norm_num [e, Fin.sum_univ_two, Finsupp.single_apply] at hr

-- The zero row sum recovers the prescribed diagonal even at unoccupied types.
example {K : ℕ} {p₀ : StdSimplex ℝ (Fin K)} {η : Fin K → Fin K → ℝ}
    {θ : Fin K → Fin K → StdSimplex ℝ (Fin K) → ℝ}
    {ν : Fin K → Fin K → StdSimplex ℝ (Fin K)}
    {R : StdSimplex ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    {x : ℝ → StdSimplex ℝ (Fin K)} (h : IsFiniteTypeMatchingPath p₀ η θ ν R x)
    (p : StdSimplex ℝ (Fin K)) (k : Fin K) :
    R p k k = -(∑ r ∈ Finset.univ.erase k, R p k r) ∧
      HasDerivWithinAt (fun u i => (x u).weights i)
        (Matrix.vecMul (fun i => p₀.weights i) (R p₀)) (Set.Ici 0) 0 := by
  obtain ⟨-, -, -, hR, h₀, hd⟩ := h
  refine ⟨(hR p).1.diag_eq k, ?_⟩
  rw [← h₀]
  exact hd 0 le_rfl
