/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.WaveOperatorCharacteristicCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Tests for the wave operator in characteristic coordinates

Covers a d'Alembert traveling wave `u(x, t) = f(x + c t)` (zero residual), a quadratic standing
profile `u(x, t) = t^2 - x^2` (nonzero residual `2 + 2 c^2`), a mixed polynomial
`u(x, t) = x^2 t` on a proper open set, and the negative-speed generalization `c = -2`.
-/

noncomputable section

namespace MathlibExtTest.WaveOperatorCharacteristicCoordinates

open MathlibExt.Probability.FokkerPlanck (pderiv)
open MathlibExt.Analysis.PDE
open WantedExt.Analysis.WaveOperatorCharacteristicCoordinatesWanted

private lemma pderiv_sq_coord (i : Fin 2) (p : Fin 2 → ℝ) (v : Fin 2) :
    pderiv v (fun y : Fin 2 → ℝ => y i ^ 2) p = if v = i then 2 * p i else 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i p).pow 2
  rw [pderiv, h.fderiv]
  by_cases hvi : v = i <;> simp [hvi, smul_eq_mul]

/-- A left-moving d'Alembert wave `u(x, t) = (x + c t)^2` satisfies the wave equation, so both
sides of the characteristic-coordinate identity vanish (for `c > 0`, constant `x + c t` moves
toward smaller `x` as `t` increases). -/
example (c : ℝ) (hc : 0 < c) (p : Fin 2 → ℝ) :
    let u : (Fin 2 → ℝ) → ℝ := fun y => (y 0 + c * y 1) ^ 2
    let W : (Fin 2 → ℝ) → ℝ := fun q => u ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * c)]
    pderiv 1 (fun y => pderiv 1 u y) p - c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p = 0 ∧
      -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1] = 0 := by
  intro u W
  have hu : ContDiffOn ℝ 2 u Set.univ := by
    refine (ContDiff.contDiffOn ?_)
    fun_prop
  have hW_eq : W = fun q : Fin 2 → ℝ => q 0 ^ 2 := by
    funext q
    simp only [W, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    have hne : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hW0 : (fun q => pderiv 0 W q) = fun q => 2 * q 0 := by
    funext q
    rw [hW_eq, pderiv_sq_coord 0 q 0]
    simp
  have hW01 : pderiv 1 (fun q => pderiv 0 W q) ![p 0 + c * p 1, p 0 - c * p 1] = 0 := by
    rw [hW0]
    have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2)
      ![p 0 + c * p 1, p 0 - c * p 1]).const_mul (2 : ℝ)
    rw [pderiv, h.fderiv]
    simp
  have hthm := wave_operator_characteristic_coordinates c hc Set.univ isOpen_univ u hu p trivial
  change pderiv 1 (fun y => pderiv 1 u y) p - c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p =
    -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1] at hthm
  rw [hW01, mul_zero] at hthm
  exact ⟨hthm, by rw [hW01, mul_zero]⟩

/-- For the non-homogeneous profile `u(x, t) = t^2 - x^2`, the wave operator equals
`2 + 2 c^2`, matching `-4 c^2 W_{ξη}`. -/
example (c : ℝ) (hc : 0 < c) (p : Fin 2 → ℝ) :
    let u : (Fin 2 → ℝ) → ℝ := fun y => y 1 ^ 2 - y 0 ^ 2
    let W : (Fin 2 → ℝ) → ℝ := fun q => u ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * c)];
    -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1] =
      2 + 2 * c ^ 2 := by
  intro u W
  have hu : ContDiffOn ℝ 2 u Set.univ := by
    refine (ContDiff.contDiffOn ?_)
    fun_prop
  have hthm := wave_operator_characteristic_coordinates c hc Set.univ isOpen_univ u hu p trivial
  change pderiv 1 (fun y => pderiv 1 u y) p - c ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p =
    -4 * c ^ 2 * pderiv 1 (fun y => pderiv 0 W y) ![p 0 + c * p 1, p 0 - c * p 1] at hthm
  rw [← hthm]
  have hd : ∀ (v : Fin 2) (y : Fin 2 → ℝ),
      pderiv v u y = (if v = 1 then 2 * y 1 else 0) - (if v = 0 then 2 * y 0 else 0) := by
    intro v y
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).pow 2).fun_sub
      ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).pow 2)
    rw [pderiv, h.fderiv]
    fin_cases v <;> simp [smul_eq_mul]
  have h1 : (fun y => pderiv 1 u y) = fun y => 2 * y 1 := by
    funext y; simp [hd 1 y]
  have h0 : (fun y => pderiv 0 u y) = fun y => -(2 * y 0) := by
    funext y; simp [hd 0 y]
  rw [h1, h0]
  have d1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).const_mul (2 : ℝ)
  have d0 := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).const_mul (2 : ℝ)).fun_neg
  rw [pderiv, d1.fderiv, pderiv, d0.fderiv]
  simp
  ring

/-- The identity also holds for negative wave speed `c = -2` on a proper open set `S`. -/
example (p : Fin 2 → ℝ) (hp : 0 < p 0) :
    let u : (Fin 2 → ℝ) → ℝ := fun y => y 0 ^ 2 * y 1
    let W : (Fin 2 → ℝ) → ℝ := fun q => u ![(q 0 + q 1) / 2, (q 0 - q 1) / (2 * (-2))]
    pderiv 1 (fun y => pderiv 1 u y) p - (-2 : ℝ) ^ 2 * pderiv 0 (fun y => pderiv 0 u y) p =
      -4 * (-2 : ℝ) ^ 2 * pderiv 1 (fun y => pderiv 0 W y)
        ![p 0 + (-2) * p 1, p 0 - (-2) * p 1] := by
  intro u W
  let S : Set (Fin 2 → ℝ) := {y | 0 < y 0}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_apply 0)
  have hu : ContDiffOn ℝ 2 u S := (by fun_prop : ContDiff ℝ 2 u).contDiffOn
  exact wave_operator_characteristic_coordinates_ne_zero (-2) (by norm_num) S hS u hu p hp

end MathlibExtTest.WaveOperatorCharacteristicCoordinates
