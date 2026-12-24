/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.ChemotacticTumourImmune
import Mathlib.Tactic.NormNum

/-!
# Tests for the chemotactic tumour–immune model

The tumour-free equilibrium for $\sigma_0 = 2$ and $\delta = 1$, where it is stable on the modes
$\mu = 0, 1, 4$, and for $\sigma_0 = 1/2$, where the uniform mode has the positive eigenvalue $1/2$;
and the coexistence equilibrium $(1/2, 1/2, 1/2)$ for $\sigma_0 = 1/2$, $\delta = 1$,
$\sigma_1 = \beta = 0$, $\alpha = 1$, $\gamma = 0$ and $\ell = 1$, with the existence theorem
applied to the same parameters.
-/

namespace DomainsTest.Biology.PatternFormation.ChemotacticTumourImmune

open Polynomial Domains.Biology.PatternFormation.ChemotacticTumourImmune

/-- For $\sigma_0 = 2$ and $\delta = 1$ the tumour-free equilibrium is $(0, 2, 0)$. -/
theorem reaction_tumourFree_example :
    reaction 2 1 1 1 1 1 1 ![0, 2, 0] = 0 :=
  ((hasFDerivAt_reaction_tumourFree (σ₀ := 2) (σ₁ := 1) (δ := 1) (β := 1) (α := 1) (γ := 1)
    (ℓ := 1) one_ne_zero one_ne_zero).1 2 0).2 ⟨by norm_num, rfl⟩

/-- For $\sigma_0 = 2$, $\delta = 1$, $\ell = 1$ and unit diffusivities, the uniform mode $\mu = 0$
has the characteristic polynomial $(X + 1)^3$. -/
theorem charpoly_example :
    (modeMatrix 1 1 1 5 2 1 1 1 1 1 1 0).charpoly = (X + C 1) ^ 3 := by
  rw [((tumourFree_threshold (d₁ := 1) (d₂ := 1) (d₃ := 1) (ξ := 5) (σ₀ := 2) (σ₁ := 1)
    (δ := 1) (β := 1) (α := 1) (γ := 1) (ℓ := 1) zero_le_one zero_le_one zero_le_one one_pos
    one_pos (S := {0}) rfl (by simp)).1 0)]
  simp only [mul_zero, sub_zero, map_neg, map_one, sub_neg_eq_add]
  norm_num
  ring

/-- For $\sigma_0 = 2 > \delta = 1$, every eigenvalue on the modes $\mu = 0, 1, 4$ has negative
real part, whatever the chemotactic sensitivity. -/
theorem stable_example (ξ : ℝ) :
    ∀ μ ∈ ({0, 1, 4} : Set ℝ), ∀ z : ℂ,
      ((modeMatrix 1 1 1 ξ 2 1 1 1 1 1 1 μ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        z.re < 0 :=
  ((tumourFree_threshold (d₁ := 1) (d₂ := 1) (d₃ := 1) (ξ := ξ) (σ₀ := 2) (σ₁ := 1) (δ := 1)
    (β := 1) (α := 1) (γ := 1) (ℓ := 1) zero_le_one zero_le_one zero_le_one one_pos one_pos
    (S := {0, 1, 4}) (by simp) (by norm_num)).2.1).2 (by norm_num)

/-- For $\sigma_0 = 1/2 < \delta = 1$, some mode has an eigenvalue with positive real part. -/
theorem unstable_example :
    ∃ μ ∈ ({0, 1} : Set ℝ), ∃ z : ℂ,
      ((modeMatrix 1 1 1 1 (1 / 2) 1 1 1 1 1 1 μ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧
        0 < z.re :=
  ((tumourFree_threshold (d₁ := 1) (d₂ := 1) (d₃ := 1) (ξ := 1) (σ₀ := 1 / 2) (σ₁ := 1)
    (δ := 1) (β := 1) (α := 1) (γ := 1) (ℓ := 1) zero_le_one zero_le_one zero_le_one one_pos
    one_pos (S := {0, 1}) (by simp) (by norm_num)).2.2.1).2 (by norm_num)

/-- For $\sigma_0 = 1/2$, $\delta = 1$, $\sigma_1 = \beta = 0$, $\alpha = 1$, $\gamma = 0$ and
$\ell = 1$, the state $(1/2, 1/2, 1/2)$ is a coexistence equilibrium. -/
theorem coexistence_example :
    0 < (1 / 2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧
      reaction (1 / 2) 0 1 0 1 0 1 ![1 / 2, 1 / 2, 1 / 2] = 0 :=
  (coexistence_iff one_ne_zero _ _ _).2
    ⟨by norm_num, by norm_num, by norm_num,
      by norm_num [chemokineLevel], by norm_num [chemokineLevel],
      by norm_num [coexistenceFunction, chemokineLevel]⟩

/-- For the same parameters, the existence theorem gives a coexistence equilibrium. -/
theorem exists_coexistence_example :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, coexistenceFunction (1 / 2) 0 1 0 1 0 1 u = 0 ∧
      reaction (1 / 2) 0 1 0 1 0 1 ![u, 1 - u, chemokineLevel 1 0 1 u] = 0 ∧
      0 ≤ chemokineLevel 1 0 1 u ∧ (0 < (1 : ℝ) ∨ 0 < (0 : ℝ) → 0 < chemokineLevel 1 0 1 u) := by
  have h := exists_coexistence (σ₀ := 1 / 2) (σ₁ := 0) (δ := 1) (β := 0) (α := 1) (γ := 0)
    (ℓ := 1) zero_le_one le_rfl one_pos
  exact h.1 (by norm_num) (h.2.2 (by norm_num) le_rfl)

end DomainsTest.Biology.PatternFormation.ChemotacticTumourImmune
