/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.WaveOperatorCharacteristicCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Tests for the wave operator in characteristic coordinates

Compile-time checks for `wave_operator_characteristic_coordinates`, in the namespace
`WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted`: for $c > 0$, a twice
continuously differentiable solution of $u_{tt} = c^2 u_{xx}$ on an open set has
$W_{\xi\eta} = 0$ at $(x + c t, x - c t)$ for each of its points $(x, t)$, and for
$u(x, t) = t^2$ and $c = 1$, where $W(\xi, \eta) = ((\xi - \eta)/2)^2$, one gets
$W_{\xi\eta} = -1/2$.
-/

namespace MathlibExtTest.Analysis.PDE.WaveOperatorCharacteristicCoordinates

open MathlibExt.Probability.FokkerPlanck (pderiv)
open WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted

-- For `c > 0`, a twice continuously differentiable solution of `u_tt = c ^ 2 u_xx` on an open set
-- has `W_ξη = 0` at `(x + c t, x - c t)` for each of its points `(x, t)`.
example (c : ℝ) (hc : 0 < c) (S : Set (Fin 2 → ℝ)) (hS : IsOpen S) (u : (Fin 2 → ℝ) → ℝ)
    (hu : ContDiffOn ℝ 2 u S)
    (hwave : ∀ p ∈ S,
      pderiv 1 (fun y => pderiv 1 u y) p = c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p)
    (p : Fin 2 → ℝ) (hp : p ∈ S) :
    pderiv 1 (fun y => pderiv 0 (fun q => u ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * c)]) y)
      ![p 0 + c * p 1, p 0 - c * p 1] = 0 := by
  have h := wave_operator_characteristic_coordinates c hc S hS u hu p hp
  beta_reduce at h
  rw [hwave p hp, sub_self] at h
  have hc2 : -4 * c ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc.ne')
  exact (mul_eq_zero.mp h.symm).resolve_left hc2

-- For `u(x, t) = t ^ 2` and `c = 1`: `u_tt = 2` and `u_xx = 0`, so `W_ξη = -1 / 2` for
-- `W(ξ, η) = ((ξ - η) / 2) ^ 2`.
example (p : Fin 2 → ℝ) :
    pderiv 1 (fun y => pderiv 0 (fun q : Fin 2 → ℝ => ((q 0 - q 1) / (2 * 1)) ^ 2) y)
      ![p 0 + 1 * p 1, p 0 - 1 * p 1] = -1 / 2 := by
  have h := wave_operator_characteristic_coordinates 1 one_pos Set.univ isOpen_univ
    (fun r => r 1 ^ 2) ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 2).contDiffOn p
    (Set.mem_univ p)
  have h1 : (fun y : Fin 2 → ℝ => pderiv 1 (fun r : Fin 2 → ℝ => r 1 ^ 2) y) =
      fun y => 2 * y 1 := by
    funext y
    simp only [pderiv]
    rw [((hasFDerivAt_apply (1 : Fin 2) y).pow 2).fderiv]
    simp
  have h0 : (fun y : Fin 2 → ℝ => pderiv 0 (fun r : Fin 2 → ℝ => r 1 ^ 2) y) = fun _ => 0 := by
    funext y
    simp only [pderiv]
    rw [((hasFDerivAt_apply (1 : Fin 2) y).pow 2).fderiv]
    simp
  have h2 : pderiv 1 (fun y : Fin 2 → ℝ => 2 * y 1) p = 2 := by
    simp only [pderiv]
    rw [((hasFDerivAt_apply (1 : Fin 2) p).const_mul 2).fderiv]
    simp
  have h3 : pderiv 0 (fun _ : Fin 2 → ℝ => (0 : ℝ)) p = 0 := by
    simp only [pderiv]
    rw [(hasFDerivAt_const (0 : ℝ) p).fderiv]
    rfl
  beta_reduce at h
  rw [h1, h0, h2, h3] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

end MathlibExtTest.Analysis.PDE.WaveOperatorCharacteristicCoordinates
