/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Kinetics.ReactionDiffusionStrongSolution

/-! Tests for strong solutions of reaction-diffusion systems with homogeneous Neumann conditions:
the domain and the initial condition can be read off a strong solution, a system with no
components only asks for the domain, and a strong solution restricts to every shorter time
interval. -/

open Set
open scoped ENNReal
open Domains.Chemistry.Kinetics.ReactionDiffusion
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis (HasBoundaryOfClass)

namespace DomainsTest.Chemistry.Kinetics.ReactionDiffusionStrongSolution

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
  {f : (Fin m → ℝ) → Fin m → ℝ} {u₀ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ≥0∞}
  {u : Fin m → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

-- The domain of a strong solution is open, with boundary of class `C²`.
example (h : IsStrongSolution Ω d f u₀ T u) : IsOpen Ω ∧ HasBoundaryOfClass 2 Ω :=
  ⟨(isStrongSolution_iff.1 h).1.1, (isStrongSolution_iff.1 h).1⟩

-- A strong solution starts from the initial data.
example (h : IsStrongSolution Ω d f u₀ T u) (i : Fin m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : u i 0 x = u₀ i x := by
  exact ((isStrongSolution_iff.1 h).2 i).2.2.2.2.2 x hx

-- With no components, every function is a strong solution on an open set with `C²` boundary.
example (hΩ : HasBoundaryOfClass 2 Ω) (d : Fin 0 → ℝ) (f : (Fin 0 → ℝ) → Fin 0 → ℝ)
    (u₀ : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (u : Fin 0 → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStrongSolution Ω d f u₀ T u :=
  isStrongSolution_iff.2 ⟨hΩ, fun i => i.elim0⟩

-- A strong solution on `(0, T)` is a strong solution on `(0, T')` for every `T' ≤ T`.
example (h : IsStrongSolution Ω d f u₀ T u) {T' : ℝ≥0∞} (hT : T' ≤ T) :
    IsStrongSolution Ω d f u₀ T' u := by
  obtain ⟨hb, hu⟩ := isStrongSolution_iff.1 h
  refine isStrongSolution_iff.2 ⟨hb, fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu i
  refine ⟨fun p _ hp => ?_, fun τ hτ hτT => h2 τ hτ (hτT.trans_le hT),
    h3.mono (prod_mono (fun t ht => ⟨ht.1, ht.2.trans_le hT⟩) subset_rfl),
    fun t ht htT => h4 t ht (htT.trans_le hT), fun t ht htT => h5 t ht (htT.trans_le hT), h6⟩
  obtain ⟨U, hU, hUu⟩ := h1 p hp
  let ι : {t : ℝ // 0 ≤ t ∧ ENNReal.ofReal t < T'} → {t : ℝ // 0 ≤ t ∧ ENNReal.ofReal t < T} :=
    fun t => ⟨t.1, t.2.1, t.2.2.trans_le hT⟩
  exact ⟨U ∘ ι, hU.comp (continuous_subtype_val.subtype_mk _), fun t => hUu (ι t)⟩

end DomainsTest.Chemistry.Kinetics.ReactionDiffusionStrongSolution
