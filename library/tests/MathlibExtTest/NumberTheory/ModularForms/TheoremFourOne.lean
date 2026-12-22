/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TheoremFourOne

open CongruenceSubgroup Matrix MetaMathlibExt.DeligneSerre41 MetaMathlibExt.WeightOneGaloisBridges
open scoped MatrixGroups

-- `frobPoly` commutes with ring homomorphisms.
example (a e : ℤ) : (MetaMathlibExt.UniformBoundModL.frobPoly a e).map (Int.castRingHom ℚ) =
    MetaMathlibExt.UniformBoundModL.frobPoly (a : ℚ) e := by
  simpa using frobPoly_map (Int.castRingHom ℚ) a e

-- The transformation law in the statement of Théorème 4.1 is `HasNebentypus` in weight one.
example {N : ℕ} [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1)
    (hfε : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : UpperHalfPlane,
      f (γ • τ) =
        ε ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) * f τ)) :
    ModularForm.HasNebentypus ε f :=
  hasNebentypus_of_law hfε

-- The trivial homomorphism from a compact group has open kernel, so it is continuous with finite
-- range.
example {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] :
    Continuous (1 : G →* H) ∧ (Set.range (1 : G →* H)).Finite :=
  continuous_and_finite_of_isOpen_ker 1 (by simp)

-- With no stable line, the first basis vector is not an eigenvector of every `ρ(σ)`.
example {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ)
    (h : ∀ L : Submodule ℂ (Fin 2 → ℂ), Module.finrank ℂ L = 1 →
      ¬∀ σ, ∀ v ∈ L, (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ L) :
    ∃ σ : G, ∀ c : ℂ,
      (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec (Pi.single 0 1) ≠ c • Pi.single 0 1 :=
  irreducible_of_not_stable_line ρ h _ (by simp)

-- The integers whose images in `ℂ` lie in the finite set `{1, 2}` lie in a finite set of integers.
example : ∃ Y' : Finset ℤ, ∀ x : ℤ, (x : ℂ) ∈ ({1, 2} : Finset ℂ) → x ∈ Y' :=
  exists_finset_of_injective Int.cast_injective _
