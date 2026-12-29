/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Ecology.ForestGrassFireMeanField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the forest–grass–fire mean-field model

The tests take parameter sets with constant grass flammability `Φ_G = 1/4` and `γ = q = β_G = 1`.
For every such set they check that `(1/2, 1/4)` is a zero of the grassland field; that the
grassland Jacobian at `(1/2, 1/4)` is Hurwitz; that the Jacobian of the reduced field at
`(0, 1/2, 1/4)` is Hurwitz if and only if
`φ_G · 1/2 + φ_A · (1 - 1/2 - 1/4) < β_F · 1/4 + Φ_F(1/2) + μ`; and that `1/2 < q / β_G`.
For the set `P₁` (`φ_G = φ_A = 1`, `β_F = 4`, `μ = 0`, `Φ_F = 0`) they check that the grassland
Jacobian at `(1/2, 1/4)` is `!![-3/2, -3/2; 1/2, -1/2]`, with trace `-2` and determinant `3/2`,
that the Jacobian of the reduced field at `(0, 1/2, 1/4)` is Hurwitz, and that the constant curve
at `(1/2, 1/4)` stays in the triangle on `[0, 1]`; for `P₂` (the same with `β_F = 0`) they check
that the Jacobian of the reduced field at `(0, 1/2, 1/4)` is not Hurwitz.
-/

namespace DomainsTest.Biology.Ecology.ForestGrassFireMeanField

open Set MetaMathlibExt MathlibExt.Analysis.ODE
open Domains.Biology.Ecology.ForestGrassFireMeanField

/-- Parameters with constant flammabilities `Φ_G = 1/4` and `Φ_F = 0`, `γ = q = β_G = 1`,
`φ_G = φ_A = 1`, `μ = 0` and `β_F = 4`. -/
private noncomputable def P₁ : Params where
  φG := 1
  φA := 1
  βF := 4
  βG := 1
  μ := 0
  q := 1
  γ := 1
  ΦG := fun _ => 1 / 4
  ΦF := fun _ => 0

/-- The parameters of `P₁` with `β_F = 0` instead. -/
private noncomputable def P₂ : Params := { P₁ with βF := 0 }

/-- For every parameter set with `γ = q = β_G = 1` and constant grass flammability `Φ_G = 1/4`,
the point `(1/2, 1/4)` is a zero of the grassland field. -/
private lemma grassField_eq_zero (P : Params) (hγ : P.γ = 1) (hq : P.q = 1) (hβ : P.βG = 1)
    (hΦ : P.ΦG = fun _ => 1 / 4) : P.grassField ![1 / 2, 1 / 4] = 0 := by
  ext i
  fin_cases i <;> norm_num [Params.grassField, hγ, hq, hβ, hΦ]

/-- For every parameter set with `γ = q = β_G = 1` and constant grass flammability `Φ_G = 1/4`:
the grassland Jacobian at `(1/2, 1/4)` is Hurwitz; the Jacobian of the reduced field at
`(0, 1/2, 1/4)` is Hurwitz if and only if
`φ_G · 1/2 + φ_A · (1 - 1/2 - 1/4) < β_F · 1/4 + Φ_F(1/2) + μ`; and `1/2 < q / β_G`. -/
private lemma steadyState_eq (P : Params) (hγ : P.γ = 1) (hq : P.q = 1) (hβ : P.βG = 1)
    (hΦ : P.ΦG = fun _ => 1 / 4) :
    ((jacobianMatrix P.grassField ![1 / 2, 1 / 4]).IsHurwitz ∧
      ((jacobianMatrix P.reducedField ![0, 1 / 2, 1 / 4]).IsHurwitz ↔
        P.φG * (1 / 2) + P.φA * (1 - 1 / 2 - 1 / 4) <
          P.βF * (1 / 4) + P.ΦF (1 / 2) + P.μ)) ∧ (1 / 2 : ℝ) < P.q / P.βG := by
  -- The main theorem applies, and its uniqueness clause identifies its steady state with
  -- `(1/2, 1/4)`.
  obtain ⟨-, s, hs, -, -, -, hsq, -, hJ2, hJ3⟩ :=
    grassland_steadyState_and_forest_invasion P (by norm_num [hγ]) (by norm_num [hq])
      (by norm_num [hβ]) (by rw [hΦ]; exact contDiff_const)
      (by rw [hΦ]; exact monotoneOn_const) (fun x _ => by norm_num [hΦ])
  have hmem : (![1 / 2, 1 / 4] : Fin 2 → ℝ) ∈ solidSimplex (Fin 2) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have hs' : s = ![1 / 2, 1 / 4] := ((hs _ hmem).1 (grassField_eq_zero P hγ hq hβ hΦ)).symm
  subst hs'
  exact ⟨⟨hJ2, by simpa using hJ3⟩, by simpa using hsq⟩

-- The bound `Ḡ < q / β_G` of the main theorem at its steady state `(1/2, 1/4)`.
/-- For `P₁`: `1/2 < q / β_G`. -/
example : (1 / 2 : ℝ) < P₁.q / P₁.βG :=
  (steadyState_eq P₁ rfl rfl rfl rfl).2

/-- For `P₁`, the grassland Jacobian at `(1/2, 1/4)` is `!![-3/2, -3/2; 1/2, -1/2]`, with trace
`-2` and determinant `3/2`. -/
example : jacobianMatrix P₁.grassField ![1 / 2, 1 / 4] = !![-3 / 2, -3 / 2; 1 / 2, -1 / 2] ∧
    (jacobianMatrix P₁.grassField ![1 / 2, 1 / 4]).trace = -2 ∧
    (jacobianMatrix P₁.grassField ![1 / 2, 1 / 4]).det = 3 / 2 := by
  have h := jacobianMatrix_grassField (P := P₁) (z := ![1 / 2, 1 / 4])
    (hasDerivAt_const (1 / 2 : ℝ) (1 / 4 : ℝ))
  have hJ : jacobianMatrix P₁.grassField ![1 / 2, 1 / 4] = !![-3 / 2, -3 / 2; 1 / 2, -1 / 2] := by
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P₁]
  refine ⟨hJ, ?_, ?_⟩ <;> rw [hJ]
  · norm_num [Matrix.trace_fin_two]
  · norm_num [Matrix.det_fin_two]

/-- For `P₁`, the grassland Jacobian at `(1/2, 1/4)` is Hurwitz. -/
example : (jacobianMatrix P₁.grassField ![1 / 2, 1 / 4]).IsHurwitz :=
  (steadyState_eq P₁ rfl rfl rfl rfl).1.1

-- The invasion inequality holds: `β_F B̄ + Φ_F(Ḡ) + μ = 1 > 3/4 = φ_G Ḡ + φ_A Ā`.
/-- For `P₁` (`β_F = 4`), the Jacobian of the reduced field at `(0, 1/2, 1/4)` is Hurwitz. -/
example : (jacobianMatrix P₁.reducedField ![0, 1 / 2, 1 / 4]).IsHurwitz :=
  (steadyState_eq P₁ rfl rfl rfl rfl).1.2.2 (by norm_num [P₁])

-- The invasion inequality fails: `β_F B̄ + Φ_F(Ḡ) + μ = 0` is not above `3/4 = φ_G Ḡ + φ_A Ā`.
/-- For `P₂` (`β_F = 0`), the Jacobian of the reduced field at `(0, 1/2, 1/4)` is not Hurwitz. -/
example : ¬ (jacobianMatrix P₂.reducedField ![0, 1 / 2, 1 / 4]).IsHurwitz := by
  rw [(steadyState_eq P₂ rfl rfl rfl rfl).1.2]
  norm_num [P₂, P₁]

-- Obtained from the forward-invariance clause of the main theorem.
/-- For `P₁`, the constant curve at `(1/2, 1/4)` stays in the triangle on `[0, 1]`. -/
example :
    ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => (![1 / 2, 1 / 4] : Fin 2 → ℝ)) t ∈ solidSimplex (Fin 2) := by
  obtain ⟨hinv, -⟩ := grassland_steadyState_and_forest_invasion P₁ (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) contDiff_const monotoneOn_const
    (fun x _ => by norm_num [P₁])
  refine hinv 1 _ (fun t _ => ?_)
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  rw [grassField_eq_zero P₁ rfl rfl rfl rfl]
  exact hasDerivWithinAt_const _ _ _

end DomainsTest.Biology.Ecology.ForestGrassFireMeanField
