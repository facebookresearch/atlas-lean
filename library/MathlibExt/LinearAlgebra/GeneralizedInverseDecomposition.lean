/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Direct-sum decompositions from a generalized inverse pair

If `a : V → W` and `σ : W → V` satisfy `a σ a = a` and `σ a σ = σ` (`σ` is a reflexive generalized
inverse of `a`), then every `v : V` decomposes uniquely as `k + σ w` with `k ∈ ker a`, and every
`w : W` uniquely as `k' + a v` with `k' ∈ ker σ`; that is, `V = ker a ⊕ range σ` and
`W = ker σ ⊕ range a`.

## Main declarations

* `LinearMap.existsUnique_decomposition_of_reflexive_generalized_inverse`
-/

@[expose] public section

namespace LinearMap

/-- If `a ∘ σ ∘ a = a` and `σ ∘ a ∘ σ = σ`, then `V = ker a ⊕ range σ` and `W = ker σ ⊕ range a`, in the
form of unique decompositions. -/
theorem existsUnique_decomposition_of_reflexive_generalized_inverse
    (K V W : Type*)
    [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (a : V →ₗ[K] W) (σ : W →ₗ[K] V)
    (ha : a.comp (σ.comp a) = a)
    (hσ : σ.comp (a.comp σ) = σ) :
    (∀ v : V, ∃! z : V × V,
      a z.1 = 0 ∧
      (∃ w : W, z.2 = σ w) ∧
      v = z.1 + z.2) ∧
    (∀ w : W, ∃! z : W × W,
      σ z.1 = 0 ∧
      (∃ v : V, z.2 = a v) ∧
      w = z.1 + z.2) := by
  have ha_apply (v : V) : a (σ (a v)) = a v := by
    have h := congrArg (fun f : V →ₗ[K] W => f v) ha
    simpa using h
  have hσ_apply (w : W) : σ (a (σ w)) = σ w := by
    have h := congrArg (fun f : W →ₗ[K] V => f w) hσ
    simpa using h
  constructor
  · intro v
    let k : V := v - σ (a v)
    let p : V := σ (a v)
    refine ⟨(k, p), ?_, ?_⟩
    · refine ⟨?_, ⟨a v, rfl⟩, ?_⟩
      · simp [k, ha_apply]
      · simp [k, p]
    · intro z hz
      rcases z with ⟨x, y⟩
      rcases hz with ⟨hx, ⟨u, hy⟩, hv⟩
      change a x = 0 at hx
      change y = σ u at hy
      change v = x + y at hv
      have hy_fixed : σ (a y) = y := by
        rw [hy]
        exact hσ_apply u
      have hav : a v = a y := by
        calc
          a v = a (x + y) := congrArg (fun q : V => a q) hv
          _ = a x + a y := by simp
          _ = a y := by simp [hx]
      have hy_eq : y = p := by
        calc
          y = σ (a y) := hy_fixed.symm
          _ = σ (a v) := congrArg (fun q : W => σ q) hav.symm
          _ = p := rfl
      have hx_eq : x = k := by
        calc
          x = (x + y) - y := by simp
          _ = v - y := congrArg (fun q : V => q - y) hv.symm
          _ = v - p := congrArg (fun q : V => v - q) hy_eq
          _ = k := rfl
      exact Prod.ext hx_eq hy_eq
  · intro w
    let k : W := w - a (σ w)
    let p : W := a (σ w)
    refine ⟨(k, p), ?_, ?_⟩
    · refine ⟨?_, ⟨σ w, rfl⟩, ?_⟩
      · simp [k, hσ_apply]
      · simp [k, p]
    · intro z hz
      rcases z with ⟨x, y⟩
      rcases hz with ⟨hx, ⟨u, hy⟩, hw⟩
      change σ x = 0 at hx
      change y = a u at hy
      change w = x + y at hw
      have hy_fixed : a (σ y) = y := by
        rw [hy]
        exact ha_apply u
      have hsw : σ w = σ y := by
        calc
          σ w = σ (x + y) := congrArg (fun q : W => σ q) hw
          _ = σ x + σ y := by simp
          _ = σ y := by simp [hx]
      have hy_eq : y = p := by
        calc
          y = a (σ y) := hy_fixed.symm
          _ = a (σ w) := congrArg (fun q : V => a q) hsw.symm
          _ = p := rfl
      have hx_eq : x = k := by
        calc
          x = (x + y) - y := by simp
          _ = w - y := congrArg (fun q : W => q - y) hw.symm
          _ = w - p := congrArg (fun q : W => w - q) hy_eq
          _ = k := rfl
      exact Prod.ext hx_eq hy_eq

end LinearMap
