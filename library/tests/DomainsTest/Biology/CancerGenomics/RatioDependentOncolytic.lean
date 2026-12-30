/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.RatioDependentOncolytic

/-!
# Tests for the ratio-dependent oncolytic virotherapy model

The infection term vanishes at the origin and on the axes, the boundary equilibria and their
linearizations at sample parameters, an interior equilibrium whose linearization is a stable focus
(so the interior equilibrium is not always a node), the field on the face $x + y = 1$, the sign of
the Dulac divergence, the case $\gamma = \delta$ in which $A_2$ is the origin, the positivity
conditions of the interior equilibrium, and the rescaling of the model.
-/

namespace DomainsTest.Biology.CancerGenomics.RatioDependentOncolytic

open Domains.Biology.CancerGenomics.RatioDependentOncolytic
open MathlibExt.Biology.Dynamics.PlanarStability

-- The infection term is `0` at the origin, the continuous extension of `xy/(x + y)`.
example : infection 0 0 = 0 := by rw [infection_eq]; norm_num

-- On the closed quadrant the infection term lies between `0` and `min x y`.
example : infection 1 3 = 3 / 4 ∧ infection 1 3 ≤ min 1 3 := by
  refine ⟨by rw [infection_eq]; norm_num, (infection_nonneg_le_min (by norm_num) (by norm_num)).2⟩

-- The origin, `A₁ = (1, 0)` and `A₂ = (0, 1/2)` are equilibria for `γ = 1`, `δ = 1/2`.
example (β : ℝ) : field β 1 (1 / 2) 0 = 0 ∧ field β 1 (1 / 2) ![1, 0] = 0 ∧
    field β 1 (1 / 2) ![0, 1 / 2] = 0 := by
  obtain ⟨h0, h1, h2, -⟩ := boundary_equilibria β (γ := 1) (δ := 1 / 2) one_ne_zero
  exact ⟨h0, h1, by norm_num at h2 ⊢; exact h2⟩

-- `A₁` is a stable node when the virus kills infected cells faster than it infects (`δ > β`).
example (γ : ℝ) : linearType (!![-1, -1 - 1; 0, 1 - 2] : Matrix (Fin 2) (Fin 2) ℝ).trace
    (!![-1, -1 - 1; 0, 1 - 2] : Matrix (Fin 2) (Fin 2) ℝ).det = .stableNode :=
  (linearization_A₁ 1 γ 2).2.1 (by norm_num)

-- `A₂` is a saddle for `β = 1/4`, `γ = 1`, `δ = 1/2`, where `βγ < δ < γ`.
example : linearType
    (!![1 / 2 / 1 - 1 / 4, 0; 1 / 4 - (1 - 1 / 2), 1 / 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).trace
    (!![1 / 2 / 1 - 1 / 4, 0; 1 / 4 - (1 - 1 / 2), 1 / 2 - 1] : Matrix (Fin 2) (Fin 2) ℝ).det =
      .saddle :=
  (linearization_A₂ (1 / 4) (γ := 1) (δ := 1 / 2) (by norm_num) (by norm_num)).2.2 (by norm_num)

-- For `β = 9/10`, `γ = 1/5`, `δ = 1/2` the interior equilibrium is `(2/9, 5/18)`.
theorem field_focus : field (9 / 10) (1 / 5) (1 / 2) ![2 / 9, 5 / 18] = 0 := by
  rw [(interior_equilibrium (β := 9 / 10) (γ := 1 / 5) (δ := 1 / 2) (by norm_num)
    (by norm_num)).1 _ _ (by norm_num) (by norm_num)]
  norm_num

-- These parameters satisfy the page's node conditions `δ < β`, `βγ < δ` and `β + γ < 1 + δ`, yet
-- the linearization at the interior equilibrium has non-real eigenvalues: a stable focus.
example : (1 / 2 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) * (1 / 5) < 1 / 2 ∧
    (9 / 10 : ℝ) + 1 / 5 < 1 + 1 / 2 ∧
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (field (9 / 10) (1 / 5) (1 / 2))
        (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) ![2 / 9, 5 / 18] ∧
      linearType J.trace J.det = .stableFocus := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  obtain ⟨hF, htr, hdet, -, -⟩ := linearization_interior (β := 9 / 10) (γ := 1 / 5) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 9) (by norm_num : (0 : ℝ) < 5 / 18)
    field_focus
  refine ⟨_, hF, ?_⟩
  rw [linearType_eq_stableFocus_iff, htr, hdet]
  norm_num

-- On the face `x + y = 1` the total population decreases at rate `δ y`.
example : field 2 3 (1 / 2) ![1 / 4, 3 / 4] 0 + field 2 3 (1 / 2) ![1 / 4, 3 / 4] 1 = -(3 / 8) := by
  rw [(field_boundary 2 3 (1 / 2) ![1 / 4, 3 / 4]).2.2.1]
  norm_num

-- The Dulac divergence `-1/y - γ/x` is negative at `(1, 1)` for `γ = 2`.
example (β : ℝ) : -1 / 1 + β / (1 + 1) ^ 2 + (-2 / 1 - β / (1 + 1) ^ 2) < 0 :=
  (dulac_divergence β 2 0 (x := 1) (y := 1) one_pos one_pos).2.2 two_pos

-- For `γ = δ` the boundary equilibrium `A₂ = (0, (γ - δ)/γ)` is the origin, which is not in
-- `Ω \ {O}`, while `A₂ ∈ Ω \ {O}` for `δ < γ`.
example (β : ℝ) : (![0, ((1 : ℝ) - 1) / 1] : Fin 2 → ℝ) = 0 ∧
    ¬ (![0, ((1 : ℝ) - 1) / 1] ∈ triangle ∧ (![0, ((1 : ℝ) - 1) / 1] : Fin 2 → ℝ) ≠ 0) ∧
    (![0, ((2 : ℝ) - 1) / 2] ∈ triangle ∧ (![0, ((2 : ℝ) - 1) / 2] : Fin 2 → ℝ) ≠ 0) := by
  refine ⟨by ext i; fin_cases i <;> simp, ?_, ?_⟩
  · rw [(boundary_equilibria β (γ := 1) (δ := 1) one_ne_zero).2.2.2.2 one_pos one_pos]
    exact lt_irrefl 1
  · exact ((boundary_equilibria β (γ := 2) (δ := 1) two_ne_zero).2.2.2.2 two_pos one_pos).2
      one_lt_two

-- The node condition set `δ < β`, `βγ < δ`, `β + γ < 1 + δ` gives a positive interior equilibrium
-- in `Ω`, here `(2/9, 5/18)` for `β = 9/10`, `γ = 1/5`, `δ = 1/2`.
example : (0 : ℝ) < 2 / 9 ∧ (0 : ℝ) < 5 / 18 ∧ (![2 / 9, 5 / 18] : Fin 2 → ℝ) ∈ triangle := by
  have h := interior_equilibrium (β := 9 / 10) (γ := 1 / 5) (δ := 1 / 2) (by norm_num) (by norm_num)
  have hpos := h.2.1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
  have hk : ((9 / 10 : ℝ) - 1 + 1 / 5 - 1 / 2) / (9 / 10 * (1 / 5 - 1) ^ 2) *
      (9 / 10 * (1 / 5) - 1 / 2) = 2 / 9 ∧
      ((9 / 10 : ℝ) - 1 + 1 / 5 - 1 / 2) / (9 / 10 * (1 / 5 - 1) ^ 2) * (1 / 2 - 9 / 10) =
        5 / 18 := by
    constructor <;> norm_num
  have hΩ := (h.2.2 hpos.1 hpos.2).1
  rw [hk.1, hk.2] at hΩ
  exact ⟨by norm_num, by norm_num, hΩ⟩

-- The saddle condition set `β < δ < βγ`, `β + γ > 1 + δ` also gives a positive interior
-- equilibrium, here for `β = 1/2`, `γ = 3`, `δ = 1`.
example : let k : ℝ := (1 / 2 - 1 + 3 - 1) / (1 / 2 * (3 - 1) ^ 2)
    0 < k * (1 / 2 * 3 - 1) ∧ 0 < k * (1 - 1 / 2) :=
  ((interior_equilibrium (β := 1 / 2) (γ := 3) (δ := 1) (by norm_num) (by norm_num)).2.1).2
    (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩)

-- Rescaling: the constant state `(K, 0)` of the unscaled model (a fixed point when its field
-- vanishes there) maps to `A₁ = (1, 0)` of the rescaled model, whose field is `0`.
example (r₂ b a : ℝ) :
    let Q : ℝ → Fin 2 → ℝ := fun _ => ![2, 0]
    HasDerivAt (fun τ : ℝ => (2 : ℝ)⁻¹ • Q (τ / 3))
      (field (b / 3) (r₂ / 3) (a / 3) ((2 : ℝ)⁻¹ • Q 5)) (3 * 5) := by
  intro Q
  refine hasDerivAt_rescale (r₁ := 3) (K := 2) (t := 5) (Q := Q) (by norm_num) (by norm_num) ?_
  convert hasDerivAt_const (5 : ℝ) (![2, 0] : Fin 2 → ℝ) using 1
  ext i
  fin_cases i <;> simp [Q, infection_eq]

end DomainsTest.Biology.CancerGenomics.RatioDependentOncolytic
