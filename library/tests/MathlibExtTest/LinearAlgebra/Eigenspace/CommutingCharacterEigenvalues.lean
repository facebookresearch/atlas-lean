/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Eigenspace.CommutingCharacterEigenvalues

open Module MetaMathlibExt.JointEigenvectors

#check @exists_chars_of_eigen
#check @exists_dirichletCharacters_of_eigen

-- The trivial actions of `(ZMod 5)ˣ` on `ℂ`: the eigenvalue `2` of `L u + R u` splits as
-- `ψ u + χ u` with `ψ * χ = 1`.
example : ∃ ψ χ : (ZMod 5)ˣ →* ℂˣ, ψ * χ = 1 ∧ ∀ u, (2 : ℂ) = ψ u + 1 * χ u :=
  exists_chars_of_eigen (V := ℂ) 1 1 (fun _ _ => Commute.one_left _) 1 id (fun _ => 1)
    (fun _ => 2) one_ne_zero (fun _ => by simp) (fun _ => by norm_num)

-- The same with Dirichlet characters modulo `5`.
example : ∃ ψ χ : DirichletCharacter ℂ 5, ψ * χ = 1 ∧ ∀ u : (ZMod 5)ˣ,
    (2 : ℂ) = ψ u + 1 * χ u :=
  exists_dirichletCharacters_of_eigen (V := ℂ) 1 1 (fun _ _ => Commute.one_left _) 1 id
    (fun _ => 1) (fun _ => 2) one_ne_zero (fun u => by simp) (fun _ => by norm_num)
