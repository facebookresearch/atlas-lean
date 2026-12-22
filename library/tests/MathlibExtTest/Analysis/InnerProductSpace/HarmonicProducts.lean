/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.HarmonicProducts

open InnerProductSpace Laplacian Set

-- The Laplacian of a square: `Δ(u²) = 2 u Δu + 2 ‖∇u‖²`.
example {u : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y ↦ u y * u y) x = 2 * u x * Δ u x + 2 * ‖gradient u x‖ ^ 2 := by
  rw [HarmonicProducts.laplacian_mul hu hu, real_inner_self_eq_norm_sq]
  ring

-- If real-valued `h` and `h²` are harmonic on an open set, the gradient of `h` vanishes there.
example {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) (hh : HarmonicOnNhd h D) (hh2 : HarmonicOnNhd (fun y ↦ h y * h y) D) :
    ∀ x ∈ D, gradient h x = 0 := fun x hx ↦ by
  have := (HarmonicProducts.harmonicOnNhd_mul_iff hD hh hh).mp hh2 x hx
  rwa [inner_self_eq_zero] at this

-- On all of `ℝⁿ`, a real-valued harmonic function with harmonic square is constant.
example {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h univ)
    (hh2 : HarmonicOnNhd (fun y ↦ h y ^ 2) univ) (x y : EuclideanSpace ℝ (Fin n)) :
    h x = h y :=
  HarmonicProducts.eq_of_harmonicOnNhd_sq isOpen_univ isConnected_univ hh hh2 (mem_univ x)
    (mem_univ y)
