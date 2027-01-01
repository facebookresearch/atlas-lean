/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.BilayerTuring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Tests for bilayer Turing instability

The exchange matrix of equal layers is checked to be the identity, homogeneous equilibria at zero
coupling to be those of the uncoupled layers, and the dispersion matrix at zero coupling to have
determinant $\lvert P \rvert \lvert Q \rvert$; the equilibrium drift is used for shared equilibria,
and the activator–inhibitor shift is evaluated at a genuine Turing point of an explicit Jacobian.
-/

open Matrix Domains.Biology.PatternFormation.BilayerTuring
open MathlibExt.Biology.Dynamics.TuringPatterns

-- When all bulk species cross, the exchange matrix is the identity.
example : exchangeMatrix (le_refl 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchangeMatrix_apply]

-- At zero coupling, homogeneous equilibria are the equilibria of the two uncoupled layers.
example (hnm : 2 ≤ 3) (fS : (Fin 2 → ℝ) → Fin 2 → ℝ) (fB : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) (uS : Fin 2 → ℝ)
    (uB : Fin 3 → ℝ) :
    IsEquilibrium hnm fS fB A B 0 uS uB ↔ fS uS = 0 ∧ fB uB = 0 := by
  simp [isEquilibrium_iff]

-- At zero coupling, the dispersion determinant factors as `|P| |Q|`.
example (hnm : 2 ≤ 3) (JS : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (JB : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (DS : ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (DB : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) (ξ δ : ℝ) (uS : Fin 2 → ℝ)
    (uB : Fin 3 → ℝ) :
    (dispersionMatrix hnm JS JB DS DB A B 0 ξ δ uS uB).det =
      (surfaceMatrix JS DS ξ δ uS).det * (ξ • DB uB - JB uB).det := by
  simp [dispersionMatrix_eq, Matrix.det_fromBlocks_zero₂₁]

-- Shared equilibria do not drift.
example (hnm : 2 ≤ 3) (fS : (Fin 2 → ℝ) → Fin 2 → ℝ) (fB : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (JS : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (uS : ℝ → Fin 2 → ℝ) (uB : ℝ → Fin 3 → ℝ) (uS' : Fin 2 → ℝ)
    (uB' : Fin 3 → ℝ) (heq : ∀ᶠ η in nhds 0, IsEquilibrium hnm fS fB A B η (uS η) (uB η))
    (hfS : HasFDerivAt fS (LinearMap.toContinuousLinearMap (Matrix.toLin' (JS (uS 0)))) (uS 0))
    (huS : HasDerivAt uS uS' 0) (huB : HasDerivAt uB uB' 0) (hJ : IsUnit (JS (uS 0)).det)
    (hsh : uS 0 = exchangeMatrix hnm *ᵥ uB 0) : uS' = 0 :=
  (equilibrium_drift hnm fS fB JS A B uS uB uS' uB' heq hfS huS huB hJ).2 hsh

-- A genuine Turing point: for `J = [[1, -1], [2, -3/2]]`, at `ξ_c = 1/3` and `δ_c = 9/2` both
-- `|P|` and `∂_ξ |P|` vanish.
example : (surfaceMatrix (fun _ => !![1, -1; 2, -3 / 2]) (fun δ _ => diffusionMatrix 1 δ) (1 / 3)
    (9 / 2) (0 : Fin 2 → ℝ)).det = 0 := by
  simp [surfaceMatrix_eq, diffusionMatrix, Matrix.det_fin_two]
  norm_num

-- At that Turing point, with `α = β = 1`, the first-order shift is `21/2 > 0`.
example : -(((surfaceMatrix (fun _ => !![1, -1; 2, -3 / 2]) (fun δ _ => diffusionMatrix 1 δ)
      (1 / 3) (9 / 2) (0 : Fin 2 → ℝ)).adjugate * Matrix.diagonal ![1, 1]).trace) /
    deriv (fun δ => (surfaceMatrix (fun _ => !![1, -1; 2, -3 / 2])
      (fun δ _ => diffusionMatrix 1 δ) (1 / 3) δ (0 : Fin 2 → ℝ)).det) (9 / 2) = 21 / 2 := by
  have hcrit : HasDerivAt (fun ξ => (surfaceMatrix (fun _ => !![1, -1; 2, -3 / 2])
      (fun δ _ => diffusionMatrix 1 δ) ξ (9 / 2) (0 : Fin 2 → ℝ)).det) 0 (1 / 3) := by
    have hfun : (fun ξ => (surfaceMatrix (fun _ => !![1, -1; 2, -3 / 2])
        (fun δ _ => diffusionMatrix 1 δ) ξ (9 / 2) (0 : Fin 2 → ℝ)).det) =
        fun ξ => 9 / 2 * (ξ * ξ) - 3 * ξ + 1 / 2 := by
      funext ξ
      simp [surfaceMatrix_eq, diffusionMatrix, Matrix.det_fin_two]
      ring
    rw [hfun]
    have h : HasDerivAt (fun ξ : ℝ => 9 / 2 * (ξ * ξ) - 3 * ξ + 1 / 2)
        (9 / 2 * (1 * (1 / 3) + 1 / 3 * 1) - 3 * 1) (1 / 3) :=
      ((((hasDerivAt_id' (1 / 3 : ℝ)).mul (hasDerivAt_id' (1 / 3 : ℝ))).const_mul (9 / 2)).sub
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul 3)).add_const (1 / 2)
    exact h.congr_deriv (by norm_num)
  rw [(activatorInhibitor_shift (fun _ => !![1, -1; 2, -3 / 2]) 0 (1 / 3) (9 / 2) 1 1 (by simp)
    (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) hcrit).2.1]
  norm_num
