/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.InertiaCharacterTower

/-!
# Tests for inertia characters in a tower

Exercises for `MathlibExt.RingTheory.RamificationInertia.InertiaCharacterTower`: a compatible
homomorphism maps inertia into inertia, and the tower formula for `θ_0`, with `θ_0` computed from
any uniformizer and in its residue form.
-/

open IsLocalRing IsDiscreteValuationRing

section Tower

variable {A B C : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [Module.IsTorsionFree A B] [Module.IsTorsionFree B C]
  [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap B C)]
  {G H : Type*} [Group G] [Group H] [MulSemiringAction G C] [MulSemiringAction H B]

-- A compatible homomorphism maps `G_0` into `H_0`, so `G_0` lands in the domain of `θ_0^B`.
example (φ : G →* H) (hφ : ∀ (g : G) (b : B), g • algebraMap B C b = algebraMap B C (φ g • b))
    (σ : Ideal.ramificationGroup G (maximalIdeal C) 0) :
    φ σ ∈ Ideal.inertia H (maximalIdeal B) := by
  rw [← Ideal.ramificationGroup_zero]
  exact Ideal.map_mem_ramificationGroup_zero φ hφ σ.2

-- The tower formula, with `θ_0^C` computed from another uniformizer of `C`.
example (φ : G →* H) (hφ : ∀ (g : G) (b : B), g • algebraMap B C b = algebraMap B C (φ g • b))
    {ϖB : B} (hϖB : Irreducible ϖB) {ϖC ϖC' : C} (hϖC : Irreducible ϖC)
    (hϖC' : Irreducible ϖC') (σ : Ideal.ramificationGroup G (maximalIdeal C) 0) :
    ResidueField.map (algebraMap B C)
        (Ideal.ramificationGroupZeroResidueHom hϖB
          ⟨φ σ, Ideal.map_mem_ramificationGroup_zero φ hφ σ.2⟩ : ResidueField B) =
      (Ideal.ramificationGroupZeroResidueHom hϖC' σ : ResidueField C) ^
        ((maximalIdeal C).ramificationIdx A / (maximalIdeal B).ramificationIdx A) := by
  rw [← Ideal.ramificationGroupZeroResidueHom_eq hϖC hϖC']
  exact Ideal.residueFieldMap_ramificationGroupZeroResidueHom_eq_pow φ hφ hϖB hϖC σ

-- The tower formula in residue form: the residue of `φ(σ)(ϖ_B)/ϖ_B` is that of
-- `(σ(ϖ_C)/ϖ_C) ^ (e(C/A) / e(B/A))`.
example (φ : G →* H) (hφ : ∀ (g : G) (b : B), g • algebraMap B C b = algebraMap B C (φ g • b))
    {ϖB : B} (hϖB : Irreducible ϖB) {ϖC : C} (hϖC : Irreducible ϖC)
    (σ : Ideal.ramificationGroup G (maximalIdeal C) 0) :
    residue C (algebraMap B C (uniformizerRatio hϖB (φ σ))) =
      residue C (uniformizerRatio hϖC (σ : G)) ^
        ((maximalIdeal C).ramificationIdx A / (maximalIdeal B).ramificationIdx A) := by
  have h := Ideal.residueFieldMap_ramificationGroupZeroResidueHom_eq_pow (A := A) φ hφ hϖB hϖC σ
  rwa [Ideal.val_ramificationGroupZeroResidueHom, Ideal.val_ramificationGroupZeroResidueHom,
    ResidueField.map_residue] at h

end Tower
