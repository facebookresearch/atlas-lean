/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.FunctionalEigenmodes
import Mathlib.Tactic.NormNum

/-!
# Tests for functional eigenmode reconstruction

The coordinate basis is a structural eigenbasis for a network with only self-loops.
Its repeated zero eigenvalue permits a commuting functional Laplacian with a nonzero
residual in that particular basis.
-/

namespace DomainsTest.Biology.Neuroscience.FunctionalEigenmodes

open Matrix WeightedGraphSignal Connectome

private def edge : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem loop_degrees : degree (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  funext i
  simp [degree, Matrix.one_apply]

example : functionalEigenmodeApproximation (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  simp [functionalEigenmodeApproximation, normalized, laplacian, loop_degrees]

example : Commute (normalized (1 : Matrix (Fin 2) (Fin 2) ℝ)) (normalized edge) ∧
    functionalEigenmodeApproximation edge 1 ≠ edge := by
  have hz : normalized (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simp [normalized, laplacian, loop_degrees]
  constructor
  · rw [hz, commute_iff_eq, zero_mul, mul_zero]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [functionalEigenmodeApproximation, diagonal_mul, mul_diagonal, diagonal_apply,
      edge] at h01

end DomainsTest.Biology.Neuroscience.FunctionalEigenmodes
