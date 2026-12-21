/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.BetHedgingPhenotypeStructured
import Mathlib.Tactic.NormNum

/-! # Tests for competing phenotype-structured populations

* At the nutrient level $S = 1$ the fittest phenotype is $1/2$, and for $\gamma = 1$ no phenotype
  has a net proliferation rate above the maximal fitness $3/4$.
* Without nutrient, with $\gamma = 4$, $d = 1$ and $\beta_1 = 1$, the Gaussian profile of mass $1$,
  mean $1$ and inverse variance $2$, beside a second population with the same profile, is a
  stationary solution of the model.
* In a constant environment without nutrient, with $\gamma = d = 1$, $\beta_H = 1/4$ and
  $\beta_L = 1/16$, the population $H$ dies out and the mass of $L$ tends to $3/4$.
-/

public section

namespace DomainsTest.Biology.Ecology.BetHedgingPhenotypeStructured

open Domains.Biology.Ecology.BetHedgingPhenotypeStructured Filter Topology

/-- At the nutrient level $S = 1$ the fittest phenotype is $\varphi(1) = 1/2$, and for $\gamma = 1$
every phenotype $x$ has net proliferation rate $g(1) - (x - \varphi(1))^2$ at most the maximal
fitness $g(1) = 3/4$. -/
theorem fittest_one : fittest 1 = 1 / 2 ∧ ∀ x : ℝ, maxFitness 1 - (x - fittest 1) ^ 2 ≤ 3 / 4 := by
  have h1 : fittest 1 = 1 / 2 := by norm_num [fittest]
  have h2 : maxFitness 1 = 3 / 4 := by norm_num [maxFitness]
  refine ⟨h1, fun x => ?_⟩
  have := ((fitness_landscape one_pos).2.2.2 1 x).1
  rw [h2] at this ⊢
  linarith

/-- Without nutrient ($S \equiv 0$, so $\varphi = g = 1$), with $\gamma = 4$, $d = 1$ and
$\beta_1 = 1$, the Gaussian profile $n(x) = \sqrt{2/(2\pi)}\,e^{-(x-1)^2}$ of mass $1$, mean $1$ and
inverse variance $2$, beside a second population with the same profile, is a stationary solution
of the model: $0 = \partial_{xx} n + \big(4(1 - (x - 1)^2) - (1 + 1)\big) n$ for every $x$. -/
theorem stationary_gaussian (x : ℝ) :
    deriv (deriv fun y => gaussianProfile 1 1 2 y) x +
      (4 * (maxFitness 0 - (x - fittest 0) ^ 2) - 1 * (1 + 1)) * gaussianProfile 1 1 2 x = 0 := by
  have hg : maxFitness 0 = 1 := by norm_num [maxFitness]
  have hφ : fittest 0 = 1 := by norm_num [fittest]
  have h := gaussian_solves (γ := 4) (d := 1) (β₁ := 1) (S := fun _ => 0) (t := 0)
    (ρ₁ := fun _ => 1) (μ₁ := fun _ => 1) (v₁ := fun _ => 2) (ρ₂ := fun _ => 1)
    (μ₂ := fun _ => 1) (v₂ := fun _ => 2) (by norm_num) (by norm_num)
    (by convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1; norm_num [hg, hφ])
    (by convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1; norm_num [hφ])
    (by convert hasDerivAt_const (0 : ℝ) (2 : ℝ) using 1; norm_num) x
  obtain ⟨hmass, hpde⟩ := h
  have hmass' := hmass
  rw [hmass] at hpde
  have := hpde.unique (hasDerivAt_const (0 : ℝ) (gaussianProfile 1 1 2 x))
  simp only [one_mul] at this ⊢
  linarith

/-- In a constant environment without nutrient ($\bar S = 0$, so $\bar g = 1$), with
$\gamma = d = 1$, $\beta_H = 1/4$ and $\beta_L = 1/16$, every solution of the reduced system with
positive initial masses and inverse variances has $\rho_H(t) \to 0$ and
$\rho_L(t) \to \gamma\bar g - \sqrt{\gamma\beta_L} = 3/4$. -/
theorem constant_no_nutrient {ρH μH vH ρL μL vL : ℝ → ℝ}
    (hH : IsReducedPopulation 1 1 (1 / 4) (fun _ => 0) (ρH + ρL) ρH μH vH)
    (hL : IsReducedPopulation 1 1 (1 / 16) (fun _ => 0) (ρH + ρL) ρL μL vL) :
    Tendsto ρH atTop (𝓝 0) ∧ Tendsto ρL atTop (𝓝 (3 / 4)) := by
  have hg : maxFitness 0 = 1 := by norm_num [maxFitness]
  have hs : √((1 : ℝ) * (1 / 16)) = 1 / 4 := by
    rw [one_mul, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨h1, -, h3⟩ :=
    constant_environment one_pos one_pos (by norm_num) (by norm_num) le_rfl hH hL
  refine ⟨h1, ?_⟩
  have := (h3 (by rw [hs, hg]; norm_num)).1
  rw [hs, hg] at this
  norm_num at this
  exact this

end DomainsTest.Biology.Ecology.BetHedgingPhenotypeStructured
