/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.KimuraThreeSTEmbedding
import Mathlib.Tactic.NormNum

open Domains.Biology.Phylogenetics.KimuraThreeST MathlibExt.LinearAlgebra.GroupBasedModel

-- Row `(0, 1)` of `K(a, b, c, d)` is `(b, a, d, c)` and row `(0, 1)` of the Hadamard matrix is
-- `(1, 1, -1, -1)`, the source's second rows.
example (a b c d : ℝ) :
    (k3Matrix a b c d (0, 1) (0, 0), k3Matrix a b c d (0, 1) (0, 1),
      k3Matrix a b c d (0, 1) (1, 0), k3Matrix a b c d (0, 1) (1, 1)) = (b, a, d, c) ∧
    (k3Hadamard (0, 1) (0, 0), k3Hadamard (0, 1) (0, 1), k3Hadamard (0, 1) (1, 0),
      k3Hadamard (0, 1) (1, 1)) = (1, 1, -1, -1) :=
  ⟨rfl, by simp (config := { decide := true }) [k3Hadamard]⟩

-- The Kimura 2ST and Jukes–Cantor labelings.
example : k2Label (1, 1) = k2Label (1, 0) ∧ k2Label (0, 1) ≠ k2Label (1, 0) := by
  decide

example : jcLabel (0, 1) = jcLabel (1, 1) ∧ jcLabel 0 ≠ jcLabel (1, 0) := by
  decide

-- Every K3 matrix is diagonalized by the Hadamard matrix.
example (a b c d : ℝ) :
    ∃ v : ZMod 2 × ZMod 2 → ℝ, k3Matrix a b c d = k3Hadamard * Matrix.diagonal v * k3Hadamard⁻¹ :=
  (k3Matrix_diagonalization.2 _).mp ⟨a, b, c, d, rfl⟩

-- The eigenvalues `x = 1/2`, `y = 1/3`, `z = 1/4` satisfy the inequalities: K3-embeddable.
example : IsEmbeddable (id : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (k3Matrix (25 / 48) (11 / 48) (7 / 48) (5 / 48)) :=
  (isEmbeddable_id_k3Matrix_iff (by norm_num [IsK3Markov])).mpr (by norm_num)

-- With distinct eigenvalues the rate matrix is unique.
example : ∃! Q, ProbabilityTheory.IsRateMatrix Q ∧
    NormedSpace.exp Q = k3Matrix (25 / 48) (11 / 48) (7 / 48) (5 / 48) := by
  have h := log_eq_k3Log_of_pairwise_ne (a := 25 / 48) (b := 11 / 48) (c := 7 / 48) (d := 5 / 48)
    (by norm_num [IsK3Markov]) (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2.2 ((h.2.2.1).mpr (by norm_num))

-- The eigenvalues `x = 1/5`, `y = 3/5`, `z = 1/2` are distinct and `x < y z`: not embeddable.
example : ¬IsMarkovEmbeddable (k3Matrix (23 / 40) (1 / 40) (9 / 40) (7 / 40)) := by
  have h := log_eq_k3Log_of_pairwise_ne (a := 23 / 40) (b := 1 / 40) (c := 9 / 40) (d := 7 / 40)
    (by norm_num [IsK3Markov]) (by norm_num) (by norm_num) (by norm_num)
  rw [h.2.2.1]
  norm_num

-- A negative eigenvalue rules out a real logarithm of K3 form.
example : ¬∃ α β γ δ : ℝ, NormedSpace.exp (k3Matrix α β γ δ) =
    k3Matrix (1 / 4) (1 / 4) (1 / 2) 0 := fun h => by
  have hy := ((exists_k3Log_iff (a := 1 / 4) (b := 1 / 4) (c := 1 / 2) (d := 0)
    (by norm_num)).1.mp h).2.2
  norm_num at hy

-- The eigenvalues `1/5`, `1/5` and `-1/5`, none of them zero: the negative one rules out a real
-- logarithm of K3 form.
example : ¬∃ α β γ δ : ℝ, NormedSpace.exp (k3Matrix α β γ δ) =
    k3Matrix (3 / 10) (3 / 10) (3 / 10) (1 / 10) := fun h => by
  have hz := ((exists_k3Log_iff (a := 3 / 10) (b := 3 / 10) (c := 3 / 10) (d := 1 / 10)
    (by norm_num)).1.mp h).2.2
  norm_num at hz

-- In eigenvalue coordinates, `M(1/2, 1/3, 1/4)` is `K(25/48, 11/48, 7/48, 5/48)`, whose eigenvalues
-- at `(0,1)`, `(1,0)` and `(1,1)` are `1/2`, `1/3` and `1/4`.
example : k3OfEigen (1 / 2) (1 / 3) (1 / 4) = k3Matrix (25 / 48) (11 / 48) (7 / 48) (5 / 48) ∧
    (k3Eigen (25 / 48) (11 / 48) (7 / 48) (5 / 48) (0, 1),
      k3Eigen (25 / 48) (11 / 48) (7 / 48) (5 / 48) (1, 0),
      k3Eigen (25 / 48) (11 / 48) (7 / 48) (5 / 48) (1, 1)) = (1 / 2, 1 / 3, 1 / 4) := by
  refine ⟨by rw [k3OfEigen_def]; norm_num, ?_⟩
  simp only [k3Eigen_apply, vec2_zero, vec2_one]
  norm_num
