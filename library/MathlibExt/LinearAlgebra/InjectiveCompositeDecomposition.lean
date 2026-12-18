/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Decomposition from an injective composite

Let `u : W → V` and `d : V → W` be `ℚ`-linear with `W` finite-dimensional and `d ∘ u` injective. Then
every `f : V` decomposes uniquely as `f = k + u w` with `k ∈ ker d`, i.e. `V = ker d ⊕ range u`.

## Main declarations

* `LinearMap.existsUnique_mem_ker_add_of_injective_comp`
-/

@[expose] public section



namespace LinearMap

/-- For rational-linear maps, if `d ∘ u` is injective and `W` is finite-dimensional, then every
`f : V` is uniquely `k + u w` with `k ∈ ker d`. -/
theorem existsUnique_mem_ker_add_of_injective_comp
    (V W : Type*)
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W]
    (u : W →ₗ[ℚ] V)
    (d : V →ₗ[ℚ] W)
    (hdu : Function.Injective (d.comp u)) :
    ∀ f : V, ∃! p : V × W,
      p.1 ∈ LinearMap.ker d ∧ f = p.1 + u p.2 := by
  have hsurj : Function.Surjective (d.comp u) := by
    rw [← LinearMap.injective_iff_surjective]
    exact hdu
  intro f
  obtain ⟨g, hg⟩ := hsurj (d f)
  change d (u g) = d f at hg
  refine ⟨(f - u g, g), ?_, ?_⟩
  · constructor
    · change d (f - u g) = 0
      simp only [map_sub, hg, sub_self]
    · dsimp
      abel
  · rintro ⟨h, g'⟩ ⟨hh, hfg⟩
    change d h = 0 at hh
    have hg' : d (u g') = d f := by
      rw [hfg, map_add, hh, zero_add]
    have hgg : g' = g := by
      apply hdu
      change d (u g') = d (u g)
      exact hg'.trans hg.symm
    subst g'
    apply Prod.ext
    · dsimp
      rw [hfg]
      abel
    · rfl

end LinearMap
