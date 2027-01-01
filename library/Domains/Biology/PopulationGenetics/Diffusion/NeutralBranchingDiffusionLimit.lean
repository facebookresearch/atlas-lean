/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion

/-!
# The diffusion limit of a neutral multitype Bienaymé–Galton–Watson process: definitions

In a multitype Bienaymé–Galton–Watson process with neutral mutation, every individual of type `i`
has a random number `S` of offspring with law `ν` (the same for all types), and each offspring has
type `j` with probability `r_{ij}`, independently. This file defines the offspring vector of one
generation, and identifies the generator `𝓛` of the neutral multitype Feller diffusion with
diffusion coefficient `1/2` and growth rate `α` through its infinitesimal drift and diffusion
coefficients.

## Main definitions

* `IsOffspringVector ν r y P S T W`: the vector `W` of the numbers of offspring of each type
  produced in one generation by `y i` parents of type `i`.
* `driftField α γ x i`: the infinitesimal drift `α xᵢ + ∑ⱼ γⱼᵢ xⱼ` of the type `i`.

## Main results

* `generator_eq_drift`: the generator of the diffusion is
  `½ ∑ᵢ xᵢ ∂ᵢ² f + ∑ᵢ (driftField α γ x i) ∂ᵢ f`.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  <https://doi.org/10.1080/15326349.2022.2083167>; read as the preprint arXiv:2107.13197v3 (April
  2022), whose numbering is used: Section 2, Eqs. (1)–(3); the published text was not checked.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The **offspring vector** of one generation of a neutral multitype branching process: for
probability laws `P` and `ν` and a row-stochastic `r`, the numbers `S i m` of offspring of the
`m`-th parent of type `i` are i.i.d. with law `ν`, each offspring `ℓ` of that parent has the
type `T i m ℓ`, equal to `j` with probability `r i j`, all of these are independent, and `W j`
counts the offspring of type `j` of the `y i` parents of each type `i`:
`W j = ∑ᵢ ∑_{m < yᵢ} ∑_{ℓ < S i m} 1{T i m ℓ = j}`.

Source: Burden and Griffiths (2023), Section 2. -/
structure IsOffspringVector {Ω : Type*} [MeasurableSpace Ω] (ν : Measure ℕ)
    (r : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℕ) (P : Measure Ω) (S : Fin d → ℕ → Ω → ℕ)
    (T : Fin d → ℕ → ℕ → Ω → Fin d) (W : Fin d → Ω → ℕ) : Prop where
  /-- All the numbers of offspring and the types of the offspring are independent. -/
  indep : iIndepFun (Sum.elim (fun p : Fin d × ℕ => S p.1 p.2)
    (fun q : Fin d × ℕ × ℕ => fun ω => ((T q.1 q.2.1 q.2.2 ω : Fin d) : ℕ))) P
  /-- The number of offspring of a parent has the law `ν`. -/
  law_S : ∀ i m, P.map (S i m) = ν
  /-- An offspring of a parent of type `i` has type `j` with mass `ENNReal.ofReal (r i j)`
  (probability `r i j` for stochastic `r`). -/
  law_T : ∀ i m ℓ j, P {ω | T i m ℓ ω = j} = ENNReal.ofReal (r i j)
  /-- The numbers of offspring of each type. -/
  W_def : ∀ j ω, W j ω = ∑ i, ∑ m ∈ Finset.range (y i), ∑ ℓ ∈ Finset.range (S i m ω),
    if T i m ℓ ω = j then 1 else 0

/-- The **infinitesimal drift** `α xᵢ + ∑ⱼ γⱼᵢ xⱼ` of the type `i` of the neutral multitype
branching diffusion with growth parameter `α` and mutation rate matrix `γ`.

Source: Burden and Griffiths (2023), Section 2, Eq. (3). -/
def driftField (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  α * x i + ∑ j, γ j i * x j

open MathlibExt.Probability.MultitypeFellerDiffusion in
/-- **The generator in terms of the infinitesimal drift and diffusion.** For the diffusion
coefficient `1/2`, the generator `𝓛` of the neutral multitype Feller diffusion is
`½ ∑ᵢ xᵢ ∂ᵢ² f + ∑ᵢ (α xᵢ + ∑ⱼ γⱼᵢ xⱼ) ∂ᵢ f`.

Source: Burden and Griffiths (2023), Section 2, Eq. (3) (derived here). -/
theorem generator_eq_drift (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    generator (1 / 2) α γ f x =
      1 / 2 * ∑ i, x i * lineDeriv ℝ (fun y => lineDeriv ℝ f y (Pi.single i 1)) x (Pi.single i 1) +
        ∑ i, driftField α γ x i * lineDeriv ℝ f x (Pi.single i 1) := by
  unfold generator driftField
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  ring

end Domains.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit
