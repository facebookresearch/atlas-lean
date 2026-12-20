/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.RiemannSurface.DegreeOne

/-!
# Tests for holomorphic maps of degree one
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.DegreeOne

open _root_.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [Nonempty Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

-- A biholomorphism has degree `1`.
example (Φ : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) : degree Φ Φ.contMDiff = 1 :=
  (degree_eq_one_iff Φ.contMDiff).mpr ⟨Φ, rfl⟩

-- In particular the identity of a nonempty compact Riemann surface has degree `1`.
example [Nonempty X] : degree (id : X → X) (Diffeomorph.refl 𝓘(ℂ) X ω).contMDiff = 1 :=
  (degree_eq_one_iff _).mpr ⟨Diffeomorph.refl 𝓘(ℂ) X ω, rfl⟩

-- A map of degree `1` is bijective, with a holomorphic inverse.
example (f : X → Y) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (h : degree f hf = 1) :
    Function.Bijective f ∧ ∃ g : Y → X, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g ∧ Function.LeftInverse g f := by
  obtain ⟨Φ, rfl⟩ := (degree_eq_one_iff hf).mp h
  exact ⟨Φ.bijective, Φ.symm, Φ.symm.contMDiff, Φ.symm_apply_apply⟩

-- A constant map does not have degree `1`.
example (y₀ : Y) :
    degree (fun _ : X ↦ y₀) contMDiff_const ≠ 1 := by
  rw [(degree_eq_zero_iff contMDiff_const).mpr fun _ _ ↦ rfl]
  exact zero_ne_one

end MathlibExtTest.Geometry.Manifold.RiemannSurface.DegreeOne
