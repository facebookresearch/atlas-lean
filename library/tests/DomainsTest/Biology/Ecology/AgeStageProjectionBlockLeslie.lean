/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AgeStageProjectionBlockLeslie
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of the age-by-stage projection and its block-Leslie form -/

open Matrix MathlibExt.Biology.Ecology.Leslie WantedExt.Biology.VecPermutationWanted

-- A direct check of the defining products in dimension one.
example (u f d h : ℝ) :
    ageStageProjection 1 1 (fun _ => !![u]) (fun _ => !![f]) (fun _ => !![d]) (fun _ => !![h])
      (0, 0) (0, 0) = d * u + h * f := by
  simp [ageStageProjection, vecPerm, Matrix.mul_apply, Fintype.sum_prod_type]

-- With unequal numbers of ages and stages, put both contributions in a single off-diagonal
-- entry: the initial age is 0, but the final stage is 1.
example (u f d h : ℝ) :
    ageStageProjection 2 3 (Pi.single 0 (single 1 0 u)) (Pi.single 0 (single 1 0 f))
      (Pi.single 1 (single 2 0 d)) (Pi.single 1 (single 2 0 h)) (2, 1) (0, 0) =
        d * u + h * f := by
  simp [ageStageProjection_apply]

-- With only one age class, the terminal block coincides with the first row.
example (s : ℕ) (U F : Fin 1 → Matrix (Fin s) (Fin s) ℝ)
    (hU : ∀ j i k, 0 ≤ U j i k) (hF : ∀ j i k, 0 ≤ F j i k) (i k : Fin s) :
    ageStageProjection s 1 U F (fun _ => 1) (fun _ => 1) (0, i) (0, k) =
      F 0 i k + U 0 i k := by
  rw [ageStageProjection_blockLeslie s 1 U F _ _ hU hF]
  · simp
  all_goals
    intro j
    ext a b
    simp [Matrix.one_apply, Subsingleton.elim a b, leslieMatrix_apply]

-- With two ages, both initial ages send survivors to the second block row.
example (s : ℕ) (U F : Fin 2 → Matrix (Fin s) (Fin s) ℝ)
    (hU : ∀ j i k, 0 ≤ U j i k) (hF : ∀ j i k, 0 ≤ F j i k)
    (a b : Fin 2) (i k : Fin s) :
    ageStageProjection s 2 U F (fun _ => !![0, 0; 1, 1]) (fun _ => !![1, 1; 0, 0])
      (a, i) (b, k) = if a = 0 then F b i k else U b i k := by
  rw [ageStageProjection_blockLeslie s 2 U F _ _ hU hF]
  · fin_cases a <;> fin_cases b <;> norm_num [leslieMatrix_apply]
  all_goals
    intro j
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [leslieMatrix_apply]
