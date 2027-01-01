/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CenterLines

open Matrix

/-- A central element of `GL₃(F)` is a nonzero scalar matrix. -/
example {F : Type*} [Field F] (A : GL (Fin 3) F) (hA : A ∈ Subgroup.center (GL (Fin 3) F)) :
    ∃ c : F, c ≠ 0 ∧ (A : Matrix (Fin 3) (Fin 3) F) = Matrix.scalar (Fin 3) c :=
  ((Matrix.GeneralLinearGroup.tfae_mem_center_preserves_lines_scalar (by norm_num) A).out 1 3).mp hA

/-- An element of `GL₂(F)` preserving every line is central. -/
example {F : Type*} [Field F] (A : GL (Fin 2) F)
    (hA : ∀ v : Fin 2 → F, (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ Submodule.span F {v}) :
    A ∈ Subgroup.center (GL (Fin 2) F) :=
  ((Matrix.GeneralLinearGroup.tfae_mem_center_preserves_lines_scalar le_rfl A).out 1 2).mpr hA
