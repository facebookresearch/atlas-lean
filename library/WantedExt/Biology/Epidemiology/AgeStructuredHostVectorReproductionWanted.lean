/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Reproduction number with three human age classes and one vector population

Human coordinates are pairs: age (juvenile, adult, senior), then stage (exposed,
asymptomatic, symptomatic). Vector coordinates are exposed, then infectious. In each
transfer matrix the column is the starting compartment and the row is the destination.
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredHostVectorReproductionWanted

open MathlibExt.Biology.Epidemiology

/-- At the disease-free equilibrium, the spectral radius of the next-generation matrix
is the square root of the sum over ages of the products of two counts. `RiM i` counts
new human infections at age `i` per infectious vector. `RMi i` counts vectors reaching
infectiousness per human first exposed at age `i`: the column of `VH⁻¹` gives the mean
times spent in each human compartment, including those reached by maturation.

All rates are nonnegative, with positive juvenile recruitment and positive natural
mortality in every population. The asymptomatic fractions `p` and per-bite transmission
probabilities `β`, `βM` lie in `[0,1]`. Maturation preserves infection stage, and both
infectious stages contribute equally to vector exposure. The counts are age-specific,
not the individual factors of the source's factored expression.

Source: F. B. Agusto, S. Easley, K. Freeman and M. Thomas, *Mathematical model of three
age-structured transmission dynamics of chikungunya virus*, Computational and Mathematical
Methods in Medicine (2016), 4320514, §2 (10), §3.1, Lemmas 1–2 and Eq. (18). -/
theorem_wanted R0_eq_sqrt_sum
    (πJ πM α ξ bM μM σM βM : ℝ) (μ σ γA γS p β : Fin 3 → ℝ)
    (hπJ : 0 < πJ) (hπM : 0 ≤ πM) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hbM : 0 ≤ bM)
    (hμM : 0 < μM) (hσM : 0 ≤ σM) (hβM : βM ∈ Set.Icc 0 1)
    (hμ : ∀ i, 0 < μ i) (hσ : ∀ i, 0 ≤ σ i) (hγA : ∀ i, 0 ≤ γA i)
    (hγS : ∀ i, 0 ≤ γS i) (hp : ∀ i, p i ∈ Set.Icc 0 1) (hβ : ∀ i, β i ∈ Set.Icc 0 1) :
    let m := ![α, ξ, 0]
    let d := fun i => μ i + m i
    let SJ := πJ / d 0
    let SA := α * SJ / d 1
    let S := ![SJ, SA, ξ * SA / d 2]
    let NH := ∑ i, S i
    let toHuman := fun i => β i * bM * S i / NH
    let toVector := βM * bM * (πM / μM) / NH
    let FHM : Matrix (Fin 3 × Fin 3) (Fin 2) ℝ := Matrix.of fun h v =>
      if h.2 = 0 ∧ v = 1 then toHuman h.1 else 0
    let FMH : Matrix (Fin 2) (Fin 3 × Fin 3) ℝ := Matrix.of fun v h =>
      if v = 0 ∧ h.2 ≠ 0 then toVector else 0
    let F := Matrix.fromBlocks 0 FHM FMH 0
    let stage := fun i =>
      !![d i + σ i, 0, 0;
         -(p i * σ i), d i + γA i, 0;
         -((1 - p i) * σ i), 0, d i + γS i]
    let VH : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := Matrix.of fun h k =>
      if h.1 = k.1 then stage h.1 h.2 k.2
      else if k.1.val + 1 = h.1.val ∧ h.2 = k.2 then -m k.1 else 0
    let VM := !![μM + σM, 0; -σM, μM]
    let V := Matrix.fromBlocks VH 0 0 VM
    let RiM := fun i => toHuman i / μM
    let RMi := fun i => toVector *
      (∑ j, (VH⁻¹ (j, 1) (i, 0) + VH⁻¹ (j, 2) (i, 0))) * (σM / (σM + μM))
    NextGenerationMatrix.R0 F V = Real.sqrt (∑ i, RiM i * RMi i)

end WantedExt.Biology.Epidemiology.AgeStructuredHostVectorReproductionWanted
