/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.NebentypusIntegralLattice

open MetaMathlibExt.IntegralModelWeightOne

-- The values of a Dirichlet character modulo `5` are algebraic integers.
example (ε : DirichletCharacter ℂ 5) (d : ZMod 5) : IsIntegral ℤ (ε d) :=
  isIntegral_dirichletCharacter ε d

-- The forms of type `(1, ε)` on `Γ₀(23)` with coefficients in `ℤ[ε]` form a finitely generated
-- `ℤ`-module.
example (ε : DirichletCharacter ℂ 23) : Module.Finite ℤ (nebentypusIntLattice 23 1 ε) :=
  nebentypusIntLattice_fg 1 ε

open CongruenceSubgroup ModularFormClass in
open scoped MatrixGroups ModularForm in
/-- Both span statements, with integral coefficients after every `Γ₀(23)`-translate, follow from
the integral structure in weight `1` on `Γ₁(23)`. -/
example (h : ModularForm.HasIntegralStructureGamma1 23 1) :
    Submodule.span ℂ {f : ModularForm (Gamma1 23) 1 | ∀ γ : SL(2, ℤ), γ ∈ Gamma0 23 → ∀ n,
        ∃ m : ℤ, qCoeff (⇑f ∣[(1 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)) n =
          m} = ⊤ ∧
      Submodule.span ℂ {f : CuspForm (Gamma1 23) 1 | ∀ γ : SL(2, ℤ), γ ∈ Gamma0 23 → ∀ n,
        ∃ m : ℤ, qCoeff (⇑f ∣[(1 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)) n =
          m} = ⊤ :=
  ⟨h.1, h.2⟩
