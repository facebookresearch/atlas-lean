/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Transitive
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Topological transitivity from a dense recurrent orbit

Let a monoid `M` act on a topological space `X` by continuous maps. If the orbit of `x` is dense and
`x` is a limit of points `z` that return near every point `s • z` of their own orbit (that is,
`z ∈ closure (M • (s • z))` for all `s`), then the action is topologically transitive.

For a group action a dense orbit suffices; for monoid actions the recurrence condition is what
lets the orbit come back to an open set it has left.

## Main results

* `MulAction.isTopologicallyTransitive_of_dense_orbit`: the transitivity criterion.
-/

@[expose] public section

open Set Topology

namespace MulAction

/-- If the orbit of `x` is dense and `x` lies in the closure of the points `z` with
`z ∈ closure (range (· • (s • z)))` for every `s`, then the action is topologically transitive. -/
theorem isTopologicallyTransitive_of_dense_orbit {M X : Type*} [Monoid M] [TopologicalSpace X]
    [MulAction M X] [ContinuousConstSMul M X] (x : X)
    (hx_trans : Dense (range (fun t : M => t • x)))
    (hx_lim : x ∈ closure {z : X | ∀ s : M, z ∈ closure (range (fun t : M => t • (s • z)))}) :
    IsTopologicallyTransitive M X := by
  refine ⟨fun {U V} hUo hUn hVo hVn => ?_⟩
  obtain ⟨_, hyU, t₀, rfl⟩ := hx_trans.inter_open_nonempty U hUo hUn
  obtain ⟨_, hvV, s₀, rfl⟩ := hx_trans.inter_open_nonempty V hVo hVn
  have hW : (fun y => s₀ • y) ⁻¹' V ∩ (fun y => t₀ • y) ⁻¹' U ∈ 𝓝 x :=
    ((hVo.preimage (continuous_const_smul s₀)).inter
      (hUo.preimage (continuous_const_smul t₀))).mem_nhds ⟨hvV, hyU⟩
  rw [mem_closure_iff_nhds] at hx_lim
  obtain ⟨z, ⟨hzV, hzU⟩, hz⟩ := hx_lim _ hW
  have hz_cl : z ∈ closure (range (fun τ : M => τ • (t₀ • z))) := hz t₀
  rw [mem_closure_iff_nhds] at hz_cl
  have hzV_nhd : (fun y => s₀ • y) ⁻¹' V ∈ 𝓝 z :=
    (hVo.preimage (continuous_const_smul s₀)).mem_nhds hzV
  obtain ⟨_, hwV, τ, rfl⟩ := hz_cl _ hzV_nhd
  exact ⟨s₀ * τ, (s₀ * τ) • (t₀ • z), smul_mem_smul_set hzU, by rw [mul_smul]; exact hwV⟩

end MulAction
