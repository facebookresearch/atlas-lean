/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Quantum.SparseUnitarityCertificate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # A hidden imaginary column correlation -/

namespace MathlibExtTest.SparseUnitarityCertificate

open Matrix Complex Matrix.UnitaryProbes
open BornRegisters (weight)

private noncomputable def bad : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; 0, 0]

-- Both columns have length one. Even their real sum has the correct squared length.
example : weight (bad.col 0) = 1 ∧ weight (bad.col 1) = 1 ∧
    weight (bad.col 0 + bad.col 1) = 2 := by
  norm_num [weight, Fin.sum_univ_two, bad, Matrix.col_apply, Complex.normSq_apply]

-- The imaginary probe is annihilated, which the real sum does not detect.
example : ¬ Passes bad := by
  rintro ⟨_, hp⟩
  have hi := (hp 0 1 (by decide)).2
  norm_num [mulVec_add, mulVec_smul, mulVec_single_one, weight, Fin.sum_univ_two,
    bad, Matrix.col_apply] at hi

example : Passes (1 : Matrix (Fin 0) (Fin 0) ℂ) :=
  (unitary_iff_passes _).mp (Submonoid.one_mem _)

example {A : Matrix (Fin 3) (Fin 3) ℂ} (h : Passes A) (v : Fin 3 → ℂ) :
    weight (A *ᵥ v) = weight v := (unitary_iff_preserves_energy A).mp ((unitary_iff_passes A).mpr h) v

end MathlibExtTest.SparseUnitarityCertificate
