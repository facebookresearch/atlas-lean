/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.CanonicalEmbedding.ModuleLattice

/-! # Tests for cyclotomic module lattices in the canonical embedding -/

namespace MathlibExtTest.NumberTheory.NumberField.CanonicalEmbedding.ModuleLattice

open _root_.NumberField _root_.NumberField.ModuleLattice

variable {K : Type*} [Field K] [NumberField K] (ν : ℕ) [NeZero ν] [IsCyclotomicExtension {ν} ℚ K]

-- The coordinatewise canonical embedding evaluates each coordinate at each embedding.
example {d : ℕ} [NeZero d] (x : Fin d → K) (i : Fin d) (σ : K →+* ℂ) :
    coordCanonicalEmbedding K ν d x i σ = σ (x i) := rfl

-- Each block of the embedding lies in the real subspace: `y_{σ̄} = conj y_σ`.
example {d : ℕ} [NeZero d] (x : Fin d → K) (i : Fin d) :
    coordCanonicalEmbedding K ν d x i ∈ conjSymmetricSubspace K ν :=
  fun σ => ComplexEmbedding.conjugate_coe_eq σ (x i)

-- A combination of the basis vectors with coefficients in the ideals lies in the module.
example {d : ℕ} [NeZero d] (b : Module.Basis (Fin d) K (Fin d → K)) (I : Fin d → Ideal (𝓞 K))
    (hI : ∀ i, I i ≠ ⊥) (c : Fin d → 𝓞 K) (hc : ∀ i, c i ∈ I i) :
    ∑ i, (c i : K) • b i ∈ pseudoBasisModule ν b I hI :=
  ⟨c, hc, rfl⟩

-- Its image lies in the module lattice.
example {d : ℕ} [NeZero d] (b : Module.Basis (Fin d) K (Fin d → K)) (I : Fin d → Ideal (𝓞 K))
    (hI : ∀ i, I i ≠ ⊥) (c : Fin d → 𝓞 K) (hc : ∀ i, c i ∈ I i) :
    coordCanonicalEmbedding K ν d (∑ i, (c i : K) • b i) ∈ moduleLattice ν b I hI :=
  ⟨_, ⟨c, hc, rfl⟩, rfl⟩

-- The norm of the zero vector is zero.
example {d : ℕ} [NeZero d] : canonicalNorm ν (0 : Fin d → K) = 0 := by
  simp [canonicalNorm]

-- For `d = 1` the norm of `1` is the square root of the number `n` of field embeddings.
example : canonicalNorm ν (d := 1) (fun _ => (1 : K)) = √(Fintype.card (K →+* ℂ)) := by
  simp [canonicalNorm]

end MathlibExtTest.NumberTheory.NumberField.CanonicalEmbedding.ModuleLattice
