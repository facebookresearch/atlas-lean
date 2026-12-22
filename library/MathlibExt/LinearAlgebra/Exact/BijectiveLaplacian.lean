/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Basic.Complex.Basic

/-!
# A bijective Laplacian splits a pair of square-zero operators

Let `d` and `δ` be square-zero endomorphisms of a complex vector space `V` whose Laplacian
`d ∘ δ + δ ∘ d` is bijective. Then both `d` and `δ` are exact (`range = ker`), and `V` is the
internal direct sum of `range d` and `range δ`: the two ranges meet in `0` and together span `V`.
No finite-dimensionality is needed.

## Main declarations

* `LinearMap.exact_and_range_decomposition_of_bijective_laplacian`
-/

@[expose] public section

namespace LinearMap

/-- If `d` and `δ` are square-zero endomorphisms of a complex vector space with bijective Laplacian
`d ∘ δ + δ ∘ d`, then `range d = ker d`, `range δ = ker δ`, `range d ⊓ range δ = ⊥` and
`range d ⊔ range δ = ⊤`. -/
theorem exact_and_range_decomposition_of_bijective_laplacian
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d δ : V →ₗ[ℂ] V)
    (hd : d.comp d = 0)
    (hδ : δ.comp δ = 0)
    (hΔ : Function.Bijective (d.comp δ + δ.comp d)) :
    LinearMap.range d = LinearMap.ker d ∧
      LinearMap.range δ = LinearMap.ker δ ∧
      LinearMap.range d ⊓ LinearMap.range δ = ⊥ ∧
      LinearMap.range d ⊔ LinearMap.range δ = ⊤ := by
  have hd_apply (x : V) : d (d x) = 0 := by
    have h := congrArg (fun f : V →ₗ[ℂ] V => f x) hd
    simpa using h
  have hδ_apply (x : V) : δ (δ x) = 0 := by
    have h := congrArg (fun f : V →ₗ[ℂ] V => f x) hδ
    simpa using h
  have hcomm_d (x : V) :
      (d.comp δ + δ.comp d) (d x) =
        d ((d.comp δ + δ.comp d) x) := by
    simp [LinearMap.comp_apply, hd_apply]
  have hcomm_δ (x : V) :
      (d.comp δ + δ.comp d) (δ x) =
        δ ((d.comp δ + δ.comp d) x) := by
    simp [LinearMap.comp_apply, hδ_apply]
  have hd_exact : LinearMap.range d = LinearMap.ker d := by
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      exact (LinearMap.mem_ker).2 (hd_apply y)
    · intro x hx
      obtain ⟨y, hy⟩ := hΔ.2 x
      have hdy : d y = 0 := by
        apply hΔ.1
        calc
          (d.comp δ + δ.comp d) (d y) =
              d ((d.comp δ + δ.comp d) y) := hcomm_d y
          _ = d x := by rw [hy]
          _ = 0 := (LinearMap.mem_ker).1 hx
          _ = (d.comp δ + δ.comp d) 0 := by simp
      refine ⟨δ y, ?_⟩
      simpa [LinearMap.comp_apply, hdy] using hy
  have hδ_exact : LinearMap.range δ = LinearMap.ker δ := by
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      exact (LinearMap.mem_ker).2 (hδ_apply y)
    · intro x hx
      obtain ⟨y, hy⟩ := hΔ.2 x
      have hδy : δ y = 0 := by
        apply hΔ.1
        calc
          (d.comp δ + δ.comp d) (δ y) =
              δ ((d.comp δ + δ.comp d) y) := hcomm_δ y
          _ = δ x := by rw [hy]
          _ = 0 := (LinearMap.mem_ker).1 hx
          _ = (d.comp δ + δ.comp d) 0 := by simp
      refine ⟨d y, ?_⟩
      simpa [LinearMap.comp_apply, hδy] using hy
  have hinter :
      LinearMap.range d ⊓ LinearMap.range δ = ⊥ := by
    apply le_antisymm
    · intro x hx
      have hdx : d x = 0 := by
        rcases hx.1 with ⟨y, hy⟩
        rw [← hy]
        exact hd_apply y
      have hδx : δ x = 0 := by
        rcases hx.2 with ⟨y, hy⟩
        rw [← hy]
        exact hδ_apply y
      have hx0 : x = 0 := by
        apply hΔ.1
        calc
          (d.comp δ + δ.comp d) x = 0 := by
            simp [LinearMap.comp_apply, hdx, hδx]
          _ = (d.comp δ + δ.comp d) 0 := by simp
      simp [hx0]
    · exact bot_le
  have hsup :
      LinearMap.range d ⊔ LinearMap.range δ = ⊤ := by
    apply le_antisymm
    · exact le_top
    · intro x _hx
      obtain ⟨y, hy⟩ := hΔ.2 x
      rw [← hy]
      change
        d (δ y) + δ (d y) ∈
          LinearMap.range d ⊔ LinearMap.range δ
      exact
        (LinearMap.range d ⊔ LinearMap.range δ).add_mem
          ((show
              LinearMap.range d ≤
                LinearMap.range d ⊔ LinearMap.range δ
            from le_sup_left) ⟨δ y, rfl⟩)
          ((show
              LinearMap.range δ ≤
                LinearMap.range d ⊔ LinearMap.range δ
            from le_sup_right) ⟨d y, rfl⟩)
  exact ⟨hd_exact, hδ_exact, hinter, hsup⟩

end LinearMap
