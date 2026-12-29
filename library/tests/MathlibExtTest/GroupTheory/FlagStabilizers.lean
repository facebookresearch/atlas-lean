/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FlagStabilizers

/-!
# Tests for bases adapted to a complete flag

In the basis adapted to a complete flag over $\mathbb{F}_p$: the identity has an upper
triangular matrix, every map with an upper unitriangular matrix preserves the flag, and in
positive dimension a scalar other than $1$ does not act as the identity on the successive
quotients.
-/

open Module WantedExt.GroupTheory.FlagStabilizersWanted

-- The identity preserves the flag and acts as the identity on its quotients, so its matrix in
-- the adapted basis is upper triangular.
example (p : ℕ) [Fact p.Prime] (W : Type*) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W)
    (hV : Monotone V) (hdim : ∀ i, finrank (ZMod p) (V i) = i) :
    ∃ b : Basis (Fin (finrank (ZMod p) W)) (ZMod p) W,
      (LinearMap.toMatrix b b LinearMap.id).IsUpperTriangular := by
  obtain ⟨b, -, h⟩ := adaptedBasis_unitriangular p W V hV hdim
  exact ⟨b, ((h LinearMap.id).mp ⟨fun _ _ hv => hv, fun _ _ _ => by simp⟩).1⟩

-- A map whose matrix in the adapted basis is upper unitriangular maps every term of the flag
-- into itself.
example (p : ℕ) [Fact p.Prime] (W : Type*) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W)
    (hV : Monotone V) (hdim : ∀ i, finrank (ZMod p) (V i) = i) :
    ∃ b : Basis (Fin (finrank (ZMod p) W)) (ZMod p) W, ∀ f : W →ₗ[ZMod p] W,
      (LinearMap.toMatrix b b f).IsUpperTriangular → (∀ i, LinearMap.toMatrix b b f i i = 1) →
        ∀ i, ∀ v ∈ V i, f v ∈ V i := by
  obtain ⟨b, -, h⟩ := adaptedBasis_unitriangular p W V hV hdim
  exact ⟨b, fun f htri hdiag => ((h f).mpr ⟨htri, hdiag⟩).1⟩

-- In positive dimension, multiplication by a scalar `c ≠ 1` does not act as the identity on the
-- successive quotients of a complete flag: its diagonal entries are `c`.
example (p : ℕ) [Fact p.Prime] (W : Type*) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W)
    (hV : Monotone V) (hdim : ∀ i, finrank (ZMod p) (V i) = i) (hpos : 0 < finrank (ZMod p) W)
    (c : ZMod p) (hc : c ≠ 1) :
    ¬ ∀ i : Fin (finrank (ZMod p) W), ∀ v ∈ V i.succ,
      (c • LinearMap.id : W →ₗ[ZMod p] W) v - v ∈ V i.castSucc := by
  obtain ⟨b, -, h⟩ := adaptedBasis_unitriangular p W V hV hdim
  intro hquot
  have hpres : ∀ i, ∀ v ∈ V i, (c • LinearMap.id : W →ₗ[ZMod p] W) v ∈ V i :=
    fun _ v hv => by simpa using Submodule.smul_mem _ c hv
  have hdiag := ((h _).mp ⟨hpres, hquot⟩).2 ⟨0, hpos⟩
  rw [LinearMap.toMatrix_apply] at hdiag
  simp at hdiag
  exact hc hdiag
