/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import MathlibExt.Geometry.Manifold.RiemannSurface.Stabilizer

@[expose] public section

open Filter Topology
open scoped Manifold

namespace MathlibExtTest.Geometry.Manifold.RiemannSurface.Stabilizer

/-! The germ lemma: `z ↦ z + z ^ 2` has no iterate equal to the identity near `0`. -/

example (n : ℕ) (hn : n ≠ 0) : ¬ (fun z : ℂ ↦ z + z ^ 2)^[n] =ᶠ[𝓝 0] id := by
  intro h
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + z ^ 2) 0 := by fun_prop
  have hd : deriv (fun z : ℂ ↦ z + z ^ 2) 0 = 1 := by
    simp
  have hid := hf.eventuallyEq_id_of_iterate_eventuallyEq_id (by simp) hd hn h
  have h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z + z ^ 2 = z := nhdsWithin_le_nhds hid
  obtain ⟨z, hz, hz0⟩ := (h₁.and self_mem_nhdsWithin).exists
  have : z ^ 2 = 0 := by simpa using hz
  exact hz0 (pow_eq_zero_iff two_ne_zero |>.mp this)

/-! The multiplier of the action of `ℂˣ` on `ℂ` by multiplication, at the fixed point `0`. -/

/-- `ℂˣ` acts on `ℂ` by holomorphic maps. -/
theorem mdifferentiable_smul (u : ℂˣ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ ↦ u • z := by
  have h : (fun z : ℂ ↦ u • z) = fun z ↦ (u : ℂ) * z := funext fun z ↦ Units.smul_def u z
  rw [h]
  exact ((differentiable_const (u : ℂ)).mul differentiable_id).mdifferentiable

example (u : ℂˣ) (hu : u ∈ MulAction.stabilizer ℂˣ (0 : ℂ)) :
    RiemannSurface.stabilizerMultiplier mdifferentiable_smul 0 ⟨u, hu⟩ = u := by
  rw [RiemannSurface.stabilizerMultiplier_apply]
  have h : (chartAt ℂ (0 : ℂ) ∘ (fun z : ℂ ↦ u • z) ∘ (chartAt ℂ (0 : ℂ)).symm) =
      fun z ↦ (u : ℂ) * z := by
    funext z
    simp [Units.smul_def]
  rw [h]
  simp

/-! The general statements, in a preconnected Hausdorff one-dimensional complex manifold. -/

example {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [PreconnectedSpace X] [T2Space X] {G : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hG : ∀ g : G, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : X ↦ g • x) (p : X)
    [Finite (MulAction.stabilizer G p)] :
    Function.Injective (RiemannSurface.stabilizerMultiplier hG p) ∧
      IsCyclic (MulAction.stabilizer G p) :=
  ⟨RiemannSurface.stabilizerMultiplier_injective hG p,
    isCyclic_of_injective_ringHom (RiemannSurface.stabilizerMultiplier hG p)
      (RiemannSurface.stabilizerMultiplier_injective hG p)⟩

/-! The `n`-th roots of unity act faithfully on `ℂ` by multiplication; the stabilizer of `0` is the
whole group, which is therefore cyclic. -/

theorem rootsOfUnity_mdifferentiable (n : ℕ) (g : rootsOfUnity n ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ ↦ g • z := by
  have h : (fun z : ℂ ↦ g • z) = fun z ↦ ((g : ℂˣ) : ℂ) * z := rfl
  rw [h]
  exact ((differentiable_const _).mul differentiable_id).mdifferentiable

instance (n : ℕ) : FaithfulSMul (rootsOfUnity n ℂ) ℂ where
  eq_of_smul_eq_smul {g h} hgh := by
    have h1 := hgh 1
    change ((g : ℂˣ) : ℂ) * 1 = ((h : ℂˣ) : ℂ) * 1 at h1
    exact Subtype.ext (Units.ext (by simpa using h1))

example (n : ℕ) [NeZero n] :
    letI : Finite (MulAction.stabilizer (rootsOfUnity n ℂ) (0 : ℂ)) :=
      Finite.of_injective _ Subtype.val_injective
    IsCyclic (MulAction.stabilizer (rootsOfUnity n ℂ) (0 : ℂ)) :=
  letI : Finite (MulAction.stabilizer (rootsOfUnity n ℂ) (0 : ℂ)) :=
    Finite.of_injective _ Subtype.val_injective
  isCyclic_of_injective_ringHom
    (RiemannSurface.stabilizerMultiplier (rootsOfUnity_mdifferentiable n) 0)
    (RiemannSurface.stabilizerMultiplier_injective (rootsOfUnity_mdifferentiable n) 0)

end MathlibExtTest.Geometry.Manifold.RiemannSurface.Stabilizer
