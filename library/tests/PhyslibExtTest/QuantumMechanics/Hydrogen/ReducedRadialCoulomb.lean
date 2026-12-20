/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumMechanics.Hydrogen.ReducedRadialCoulomb
import Mathlib.Tactic.NormNum

/-!
# Checks for the half-line Coulomb operator

## i. Recovering a profile and testing the first two angular channels
-/

open QuantumMechanics.HydrogenAtom MeasureTheory Set Filter Topology

local notation "μ₊" => volume.restrict (Ioi (0 : ℝ))
local notation "ℋ" => Lp ℂ 2 μ₊

-- Every representative is recovered on positive radii, without imposing a value at zero.
example (u : ℝ → ℂ) : EqOn (reducedRadialProfile (fun r => u r / r)) u (Ioi 0) := by
  intro r hr
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))

-- In the s channel the centrifugal term disappears but the endpoint condition remains.
example (γ : {x : ℝ // 0 < x}) (f g : ℋ)
    (h : (f, g) ∈ (reducedRadialCoulombOperator γ 0).graph) :
    ∃ u v w : ℝ → ℂ, f =ᵐ[μ₊] u ∧
      (∀ᵐ r ∂μ₊, HasDerivAt u (v r) r ∧ HasDerivAt v (w r) r ∧
        g r = -w r - γ.val / (r : ℂ) * u r) ∧
      Tendsto (fun r => u r - r * v r) (𝓝[>] 0) (𝓝 0) := by
  rw [reducedRadialCoulombOperator_graph] at h
  obtain ⟨u, v, w, hf, -, hd, hlim⟩ := h
  refine ⟨u, v, w, hf, ?_, hlim rfl⟩
  filter_upwards [hd] with r hr
  refine ⟨hr.1, hr.2.1, ?_⟩
  simpa [sub_eq_add_neg] using hr.2.2

-- For ℓ = 1 the coefficient is 2/r² and no endpoint hypothesis is needed.
example (γ : {x : ℝ // 0 < x}) (f g : ℋ) (u v w : ℝ → ℂ) (hf : f =ᵐ[μ₊] u)
    (hac : ∀ a b, 0 < a → a < b → AbsolutelyContinuousOnInterval u a b ∧
      AbsolutelyContinuousOnInterval v a b)
    (hd : ∀ᵐ r ∂μ₊, HasDerivAt u (v r) r ∧ HasDerivAt v (w r) r ∧
      g r = -w r + (2 / (r : ℂ) ^ 2 - γ.val / (r : ℂ)) * u r) :
    (f, g) ∈ (reducedRadialCoulombOperator γ 1).graph := by
  rw [reducedRadialCoulombOperator_graph]
  refine ⟨u, v, w, hf, hac, ?_, by simp⟩
  filter_upwards [hd] with r hr
  refine ⟨hr.1, hr.2.1, ?_⟩
  norm_num
  exact hr.2.2
