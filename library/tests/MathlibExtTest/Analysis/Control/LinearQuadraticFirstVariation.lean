/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Star.Real
public import MathlibExt.Analysis.Control.LinearQuadraticFirstVariation
import MathlibExt.Analysis.ODE.CompactIntervalDuhamel
import MathlibExt.Analysis.ODE.Duhamel

open Matrix Set MathlibExt.Analysis.Control

namespace MathlibExtTest.Analysis.Control.LinearQuadraticFirstVariation

/-- The hypotheses of `linear_quadratic_first_variation_and_sufficiency` on the state and adjoint
maps hold for some maps, whatever the data with `0 < T`: the variation-of-constants formulas on
`[0, T]` give the state, and the whole-line formula from the final time `T`, with the state
clamped to `[0, T]` in the forcing, gives the adjoint. -/
public theorem exists_state_adjoint {n m : ℕ} {T : ℝ} (hT : 0 < T) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q QT : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    ∃ x lam : (ℝ → Fin m → ℝ) → ℝ → Fin n → ℝ,
      (∀ u : ℝ → Fin m → ℝ, ContinuousOn u (Icc 0 T) → x u 0 = x₀ ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (x u) (A *ᵥ x u t + B *ᵥ u t) (Icc 0 T) t) ∧
      ∀ u : ℝ → Fin m → ℝ, ContinuousOn u (Icc 0 T) → lam u T = QT *ᵥ x u T ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (lam u) (-(Aᵀ *ᵥ lam u t) - Q *ᵥ x u t) (Icc 0 T) t := by
  let A' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  let B' : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' B)
  let N : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (-Aᵀ))
  let x : (ℝ → Fin m → ℝ) → ℝ → Fin n → ℝ := fun u t ↦
    (NormedSpace.exp ((t - 0) • A')) x₀ +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A')) (B' (u s))
  let clamp : ℝ → ℝ := fun t ↦ min (max t 0) T
  let lam : (ℝ → Fin m → ℝ) → ℝ → Fin n → ℝ := fun u t ↦
    (NormedSpace.exp ((t - T) • N)) (QT *ᵥ x u T) +
      ∫ s in T..t, (NormedSpace.exp ((t - s) • N)) (-(Q *ᵥ x u (clamp s)))
  have hstate (u : ℝ → Fin m → ℝ) (hu : ContinuousOn u (Icc 0 T)) : x u 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (x u) (A *ᵥ x u t + B *ᵥ u t) (Icc 0 T) t := by
    obtain ⟨h0, hd, -⟩ := MathlibExt.Analysis.ODE.variation_of_constants_on_Icc A' B' hT.le u hu x₀
    exact ⟨h0, hd hT⟩
  refine ⟨x, lam, hstate, fun u hu ↦ ?_⟩
  have hxc : ContinuousOn (x u) (Icc 0 T) :=
    fun t ht ↦ ((hstate u hu).2 t ht).continuousWithinAt
  have hclamp : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hxclamp : Continuous fun s ↦ x u (clamp s) :=
    hxc.comp_continuous hclamp fun s ↦ ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩
  have hb : Continuous fun s ↦ -(Q *ᵥ x u (clamp s)) :=
    (continuous_const.matrix_mulVec hxclamp).neg
  obtain ⟨y, hy0, hyf, hy, -⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants
      N (fun s ↦ -(Q *ᵥ x u (clamp s))) T (QT *ᵥ x u T) hb
  have hyl : y = lam u := funext hyf
  subst hyl
  refine ⟨hy0, fun t ht ↦ ?_⟩
  have hct : clamp t = t := by simp [clamp, max_eq_left ht.1, min_eq_left ht.2]
  convert (hy t).hasDerivWithinAt (s := Icc 0 T) using 1
  simp [N, hct, sub_eq_add_neg]

/-- A scalar instance of the sufficiency part, for a horizon `T > 0`: for `ẋ = u` (`A = 0`,
`B = 1`) with the cost
`J(u) = ½ ∫₀ᵀ u²` (`Q = Q_T = 0`, `R = 1`), the adjoint `0` satisfies the adjoint equation, the
zero control satisfies `R u + Bᵀ λ_u = 0`, and the theorem gives `J(0) < J(w)`, that is
`0 < ∫₀ᵀ w²`, for every control `w` that is not zero on `[0, T]`. -/
example {T : ℝ} (hT : 0 < T) (w : ℝ → Fin 1 → ℝ) (hw : ContinuousOn w (Icc 0 T))
    (hne : ¬EqOn w 0 (Icc 0 T)) : 0 < ∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t := by
  obtain ⟨x, -, hx, -⟩ := exists_state_adjoint (n := 1) (m := 1) hT 0 1 0 0 0
  have hlam (u : ℝ → Fin 1 → ℝ) (_ : ContinuousOn u (Icc 0 T)) :
      (0 : Fin 1 → ℝ) = (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x u T ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ ↦ (0 : Fin 1 → ℝ))
          (-((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ 0) - (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x u t)
          (Icc 0 T) t := by
    refine ⟨by simp, fun t _ ↦ ?_⟩
    simpa using hasDerivWithinAt_const t (Icc 0 T) (0 : Fin 1 → ℝ)
  have h := (linear_quadratic_first_variation_and_sufficiency hT 0 1 0 0 1 isSymm_zero
    isSymm_zero isSymm_one 0 x hx (fun _ _ ↦ 0) hlam).2.2.2.2 0 continuousOn_const
    PosSemidef.zero PosSemidef.zero PosDef.one (fun t _ ↦ by simp)
  simpa using h.1 w hw hne

/-- A scalar instance with a terminal cost, for a horizon `T > 0`: for `ẋ = u` (`A = 0`, `B = 1`)
with `J(u) = ½ ∫₀ᵀ u² + ½ x_u(T)²` (`Q = 0`, `Q_T = 1`, `R = 1`), the state is
`x_u(t) = x₀ + ∫₀ᵗ u`, the adjoint is the constant `x_u(T)`, and the constant control
`-x₀ / (1 + T)` satisfies `R u + Bᵀ λ_u = 0`, so the theorem makes it the minimizer of `J` over
continuous controls, unique up to agreement on `[0, T]`: every continuous control that differs
from it somewhere on `[0, T]` costs strictly more. -/
example {T : ℝ} (hT : 0 < T) (x₀ : Fin 1 → ℝ) :
    let x : (ℝ → Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun u t ↦ x₀ + ∫ s in (0 : ℝ)..t, u s
    let J : (ℝ → Fin 1 → ℝ) → ℝ := fun u ↦
      (1 / 2) * (∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t) + (1 / 2) * (x u T ⬝ᵥ x u T)
    let uopt : ℝ → Fin 1 → ℝ := fun _ ↦ -(1 + T)⁻¹ • x₀
    ∀ w : ℝ → Fin 1 → ℝ, ContinuousOn w (Icc 0 T) → ¬EqOn w uopt (Icc 0 T) →
      J uopt < J w := by
  intro x J uopt w hw hne
  have hx (u : ℝ → Fin 1 → ℝ) (hu : ContinuousOn u (Icc 0 T)) : x u 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (x u)
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x u t + (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u t)
        (Icc 0 T) t := by
    obtain ⟨-, hd, -⟩ := MathlibExt.Analysis.ODE.variation_of_constants_on_Icc
      (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) hT.le u hu x₀
    refine ⟨by simp [x], fun t ht ↦ ?_⟩
    have heq (r : ℝ) : (NormedSpace.exp ((r - 0) • (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)))) x₀ +
        ∫ s in (0 : ℝ)..r, (NormedSpace.exp ((r - s) • (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))))
          (ContinuousLinearMap.id ℝ (Fin 1 → ℝ) (u s)) = x u r := by
      simp [x]
    convert (hd hT t ht).congr (fun r _ ↦ (heq r).symm) (heq t).symm using 1
    simp
  have hlam (u : ℝ → Fin 1 → ℝ) (_ : ContinuousOn u (Icc 0 T)) :
      x u T = (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x u T ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ ↦ x u T)
          (-((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ x u T) - (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x u t)
          (Icc 0 T) t := by
    refine ⟨by simp, fun t _ ↦ ?_⟩
    simpa using hasDerivWithinAt_const t (Icc 0 T) (x u T)
  have hT1 : (1 + T) ≠ 0 := by positivity
  have hstat : ∀ t ∈ Icc 0 T, (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ uopt t +
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ x uopt T = 0 := by
    intro t _
    simp only [one_mulVec, transpose_one, uopt, x, intervalIntegral.integral_const, sub_zero]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp
    ring
  have h := (linear_quadratic_first_variation_and_sufficiency hT 0 1 0 1 1 isSymm_zero
    isSymm_one isSymm_one x₀ x hx (fun u _ ↦ x u T) hlam).2.2.2.2 uopt continuousOn_const
    PosSemidef.zero PosSemidef.one PosDef.one hstat
  simpa [J] using h.1 w hw hne

end MathlibExtTest.Analysis.Control.LinearQuadraticFirstVariation
