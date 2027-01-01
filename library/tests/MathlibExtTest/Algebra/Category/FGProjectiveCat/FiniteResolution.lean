/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.FGProjectiveCat.FiniteResolution

/-!
# Tests: finite resolutions by finitely generated projective modules
-/

open CategoryTheory

universe v u

namespace MathlibExtTest.Algebra.Category.FGProjectiveCat.FiniteResolution

variable {R : Type u} [Ring R]

/-- Over a left Noetherian ring, a finitely generated module of projective dimension at most one is
the cokernel of an injective map between finitely generated projective modules. -/
example [IsNoetherianRing R] [Small.{v} R] (M : ModuleCat.{v} R) [Module.Finite R M]
    [h : HasProjectiveDimensionLE M 1] :
    ∃ (P Q : ModuleCat.{v} R) (f : P →ₗ[R] Q) (g : Q →ₗ[R] M),
      (Module.Finite R P ∧ Module.Projective R P) ∧ (Module.Finite R Q ∧ Module.Projective R Q) ∧
        Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  obtain _ | ⟨S, _, hS, h₂, _ | _⟩ :=
    (ModuleCat.hasFiniteResolutionOfLength_isFGProjective_iff M 1).2 h
  exact ⟨S.X₁, S.X₂, S.f.hom, S.g.hom, ‹_›, h₂, hS.moduleCat_injective_f,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact,
    hS.moduleCat_surjective_g⟩

/-- Over a left Noetherian ring, a finitely generated projective module has a resolution of every
length by finitely generated projective modules. -/
example [IsNoetherianRing R] [Small.{v} R] (P : ModuleCat.{v} R) [Module.Finite R P] [Projective P]
    (n : ℕ) : (ModuleCat.isFGProjective.{v} R).hasFiniteResolutionOfLength n P :=
  (ModuleCat.hasFiniteResolutionOfLength_isFGProjective_iff P n).2 inferInstance

/-- Over any ring, only finitely generated modules have such a resolution. -/
example {M : ModuleCat.{v} R} {n : ℕ}
    (h : (ModuleCat.isFGProjective.{v} R).hasFiniteResolutionOfLength n M) : Module.Finite R M := by
  obtain ⟨_, h, _⟩ | ⟨S, _, hS, ⟨_, _⟩, _⟩ := h
  · exact h
  · exact .of_surjective S.g.hom hS.moduleCat_surjective_g

end MathlibExtTest.Algebra.Category.FGProjectiveCat.FiniteResolution
