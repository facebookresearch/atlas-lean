/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.KnudsenHeinMotifs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Asymptotic normality of motif counts under the Knudsen–Hein RNA grammar

This module states, as targets, the asymptotic distribution of motifs in a random secondary
structure with `n` nucleotides drawn from the Knudsen–Hein grammar
(`Domains.Biology.ComputationalBiology.KnudsenHeinMotifs`):

* `genFun_system`: the generating functions of `S`, `L` and `F` satisfy the system of the grammar.
* `tsum_weight_eq_one_iff`: the grammar is consistent exactly when `(1 + q₁) q₂ ≥ 1`.
* `rho0_spec`: `ρ₀` is a root of `R` with `1 ≤ ρ₀ < min {1/(p₁q₂), 1/√p₃}`, and `ρ₀ = 1` exactly
  on the boundary `(1 + q₁) q₂ = 1` of the consistent region.
* `totalProb_isEquivalent`: the total probability of the structures with `n` nucleotides is
  asymptotic to `K n^{-3/2} ρ₀^{-n}`.
* `motif_clt`: for base pairs, helices, and each type of loop, if the variability condition (8)
  holds, the count is asymptotically normal, with a Kolmogorov distance `O(n^{-1/2})` to the
  standard normal law.
* `ae_variability_ne_zero`: the variability conditions hold for almost every choice of
  `(p₁, p₂, p₃) ∈ (0, 1)³`.
* `expect_basePairs`, `expect_helices`, `expect_loops`, `expect_multiBranchCount`: the asymptotic
  means of the motif counts.
* `motif_mean_relations`: the relations between the means that hold for all rule probabilities.

## References

* [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
  context-free grammar model of RNA folding* (§§2–5)][poznanovic2012asymptotic]
-/

public section

namespace WantedExt.Biology.ComputationalBiology.KnudsenHeinMotifsWanted

open Domains.Biology.ComputationalBiology.KnudsenHeinMotifs Filter Asymptotics MeasureTheory

/-- **The generating functions of the Knudsen–Hein grammar.** For any real numbers
`p₁, p₂, p₃, q₁, q₂, q₃` used as the weights of the rules `S → LS`, `L → dFd'`, `F → dFd'`,
`S → L`, `L → s` and `F → LS`, let `S(z)`, `L(z)` and `F(z)` be the formal power series
`∑ p(M) z^{n(M)}` over the derivations `M` from `S`, from `L` and from `F`, where `p(M)` is the
product of the weights of the rules that `M` applies and `n(M)` its number of nucleotides. Then
`S = p₁LS + q₁L`, `L = p₂z²F + q₂z` and `F = p₃z²F + q₃LS`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, eq. (1))][poznanovic2012asymptotic]. -/
theorem_wanted genFun_system (θ : Params) :
    genFun θ .S = PowerSeries.C θ.p₁ * genFun θ .L * genFun θ .S +
        PowerSeries.C θ.q₁ * genFun θ .L ∧
      genFun θ .L = PowerSeries.C θ.p₂ * PowerSeries.X ^ 2 * genFun θ .F +
        PowerSeries.C θ.q₂ * PowerSeries.X ∧
      genFun θ .F = PowerSeries.C θ.p₃ * PowerSeries.X ^ 2 * genFun θ .F +
        PowerSeries.C θ.q₃ * genFun θ .L * genFun θ .S

/-- **Consistency of the Knudsen–Hein grammar.** Let the rule probabilities satisfy
`pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0` for `i = 1, 2, 3`. The probabilities `p(M)` of all derivations `M`
from `S` (the products of the probabilities of the rules they apply) sum to `1` exactly when
`(1 + q₁) q₂ ≥ 1`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, eqs. (3)–(5))][poznanovic2012asymptotic]. -/
theorem_wanted tsum_weight_eq_one_iff {θ : Params} (hθ : θ.IsValid) :
    ∑' t : Derivation .S, weight θ t = 1 ↔ 1 ≤ (1 + θ.q₁) * θ.q₂

/-- **The smallest positive root of `R`.** Let the rule probabilities satisfy `pᵢ + qᵢ = 1` and
`pᵢ, qᵢ > 0` for `i = 1, 2, 3`, let `R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`, and let `ρ₀` be
the smallest positive root of `R`. Then `R(ρ₀) = 0`, `1 ≤ ρ₀ < min {1/(p₁q₂), 1/√p₃}`, and
`ρ₀ = 1` exactly when `(1 + q₁) q₂ = 1`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§3, Lemmas 3.2 and 3.3)][poznanovic2012asymptotic],
which states `1 < ρ₀` for all rule probabilities (Lemma 3.3); the bound `1 ≤ ρ₀`, with equality
exactly when `(1 + q₁) q₂ = 1`, is that of the ATLAS roadmap page *Asymptotic normality of motif
counts under the Knudsen–Hein RNA grammar*. -/
theorem_wanted rho0_spec {θ : Params} (hθ : θ.IsValid) :
    polyR θ (rho0 θ) = 0 ∧ 1 ≤ rho0 θ ∧ rho0 θ < 1 / (θ.p₁ * θ.q₂) ∧
      rho0 θ < 1 / Real.sqrt θ.p₃ ∧ (rho0 θ = 1 ↔ (1 + θ.q₁) * θ.q₂ = 1)

/-- **The total probability of the structures with `n` nucleotides.** Let the rule probabilities
satisfy `pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0` for `i = 1, 2, 3`, let `S(z) = ∑ p(M) z^{n(M)}` be the
probability generating function of the derivations `M` from `S` by their numbers of nucleotides
`n(M)`, let `ρ₀` be the smallest positive root of `R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`,
and let `α = 1 - p₁q₂ρ₀`, `β = 1 - p₃ρ₀²` and `γ = 3 - p₁q₂ρ₀ - p₃ρ₀² - p₁p₃q₂ρ₀³`. Then, as
`n → ∞`, `[zⁿ]S(z) ∼ K n^{-3/2} ρ₀^{-n}` with `K = -√(αβγ) / (2p₂q₃ρ₀² Γ(-1/2))`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§3, eq. (7))][poznanovic2012asymptotic]. -/
theorem_wanted totalProb_isEquivalent {θ : Params} (hθ : θ.IsValid) :
    (fun n : ℕ => totalProb θ n) ~[atTop] fun n : ℕ =>
      -Real.sqrt (alpha θ * beta θ * gamma θ) /
          (2 * θ.p₂ * θ.q₃ * rho0 θ ^ 2 * Real.Gamma (-1 / 2)) *
        ((n : ℝ) ^ (-(3 / 2 : ℝ)) * (rho0 θ)⁻¹ ^ n)

/-- **Asymptotic normality of the motif counts.** Let the rule probabilities satisfy
`pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0` for `i = 1, 2, 3`, and let `Xₙ` be the number of base pairs, of
helices, or of loops of one type (hairpin loops, left bulges, right bulges, internal loops or
multi-branch loops) in a random secondary structure with `n` nucleotides drawn from the grammar.
Let `ρ₀` be the smallest positive root of `R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`, and let
`C⋆(z, u)` be the polynomial of the motif from the source's quadratic equation for its bivariate
generating function, in which `u` marks the motif (for base pairs,
`C^{bp}(z, u) = (1 - p₁q₂z)² (1 - p₃z²u)² - 4p₂q₁q₂q₃z³u (1 - p₃z²u)`; the others are those of
`Motif.poly`). Assume the variability condition (8): with `C_{ij}` the partial derivative
`∂^{i+j}C⋆ / ∂zⁱ∂uʲ` at `(ρ₀, 1)`,
`ρ₀C₁₀²C₀₂ - 2ρ₀C₁₀C₁₁C₀₁ + ρ₀C₂₀C₀₁² + C₀₁²C₁₀ + ρ₀C₀₁C₁₀² ≠ 0`. Then there are constants
`μ, σ > 0` such that the normalized count `(Xₙ - μn)/√(nσ²)` converges in distribution to the
standard normal law with speed `O(n^{-1/2})`: for some `K` and every `n ≥ 1`,
`sup_x |P((Xₙ - μn)/√(nσ²) < x) - Φ(x)| ≤ K/√n`, where `Φ` is the standard normal distribution
function.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorem 2.2; Theorems
4.1–4.4)][poznanovic2012asymptotic], which give nonzero constants `μ` and `σ`; the positive
constants are those of the ATLAS roadmap page *Asymptotic normality of motif counts under the
Knudsen–Hein RNA grammar*. -/
theorem_wanted motif_clt {θ : Params} (hθ : θ.IsValid) (m : Motif)
    (hV : variability (m.poly θ) (rho0 θ) ≠ 0) :
    ∃ μ σ : ℝ, 0 < μ ∧ 0 < σ ∧ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |prob θ n (fun t => ((m.count t : ℝ) - μ * n) / Real.sqrt (n * σ ^ 2) < x) -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x| ≤ K / Real.sqrt n

/-- **The variability conditions hold almost everywhere.** For almost every `(p₁, p₂, p₃)` in
`(0, 1)³` (for Lebesgue measure), with `qᵢ = 1 - pᵢ`, every motif (base pairs, helices, hairpin
loops, left and right bulges, internal loops and multi-branch loops) satisfies the variability
condition (8): with `ρ₀` the smallest positive root of `R(z) = (1 - p₁q₂z)² (1 - p₃z²) -
4p₂q₁q₂q₃z³`, `C⋆(z, u)` the polynomial of the motif (`Motif.poly`) and `C_{ij}` the partial
derivative `∂^{i+j}C⋆ / ∂zⁱ∂uʲ` at `(ρ₀, 1)`,
`ρ₀C₁₀²C₀₂ - 2ρ₀C₁₀C₁₁C₀₁ + ρ₀C₂₀C₀₁² + C₀₁²C₁₀ + ρ₀C₀₁C₁₀² ≠ 0`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§4.6)][poznanovic2012asymptotic]. -/
theorem_wanted ae_variability_ne_zero :
    ∀ᵐ x : ℝ × ℝ × ℝ, x ∈ Set.Ioo 0 1 ×ˢ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) →
      ∀ m : Motif, variability (m.poly (Params.ofTriple x)) (rho0 (Params.ofTriple x)) ≠ 0

/-- **The mean number of base pairs.** Let the rule probabilities satisfy `pᵢ + qᵢ = 1` and
`pᵢ, qᵢ > 0` for `i = 1, 2, 3`, let `Xₙ^{bp}` be the number of base pairs in a random secondary
structure with `n` nucleotides drawn from the grammar, let `ρ₀` be the smallest positive root of
`R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`, and let `α = 1 - p₁q₂ρ₀` and
`γ = 3 - p₁q₂ρ₀ - p₃ρ₀² - p₁p₃q₂ρ₀³`. Then `E(Xₙ^{bp}) ∼ (α/γ) n`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorem 4.2; §5, the remark after Corollary
5.1)][poznanovic2012asymptotic]. -/
theorem_wanted expect_basePairs {θ : Params} (hθ : θ.IsValid) :
    (fun n : ℕ => expect θ n basePairs) ~[atTop] fun n : ℕ => alpha θ / gamma θ * n

/-- **The mean number of helices.** Let the rule probabilities satisfy `pᵢ + qᵢ = 1` and
`pᵢ, qᵢ > 0` for `i = 1, 2, 3`, let `Xₙ^{hel}` be the number of helices in a random secondary
structure with `n` nucleotides drawn from the grammar, let `ρ₀` be the smallest positive root of
`R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`, and let `α = 1 - p₁q₂ρ₀`, `β = 1 - p₃ρ₀²` and
`γ = 3 - p₁q₂ρ₀ - p₃ρ₀² - p₁p₃q₂ρ₀³`. Then `E(Xₙ^{hel}) ∼ (αβ/γ) n`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorem 4.3; §5, the remark after Corollary
5.1)][poznanovic2012asymptotic]. -/
theorem_wanted expect_helices {θ : Params} (hθ : θ.IsValid) :
    (fun n : ℕ => expect θ n helices) ~[atTop] fun n : ℕ =>
      alpha θ * beta θ / gamma θ * n

/-- **The mean numbers of loops.** Let the rule probabilities satisfy `pᵢ + qᵢ = 1` and
`pᵢ, qᵢ > 0` for `i = 1, 2, 3`, let `Xₙ^{hp}`, `Xₙ^{lb}`, `Xₙ^{rb}`, `Xₙ^{i}` and `Xₙ^{m}` be the
numbers of hairpin loops, left bulges, right bulges, internal loops and multi-branch loops in a
random secondary structure with `n` nucleotides drawn from the grammar, let `ρ₀` be the smallest
positive root of `R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`, and let `α = 1 - p₁q₂ρ₀`,
`β = 1 - p₃ρ₀²` and `γ = 3 - p₁q₂ρ₀ - p₃ρ₀² - p₁p₃q₂ρ₀³`. Then
`E(Xₙ^{hp}) ∼ ((1 + p₁q₂ρ₀)αβ/(4γ)) n`, `E(Xₙ^{lb}) ∼ (α²β/(4γ)) n`,
`E(Xₙ^{rb}) ∼ (α²β/(4γ)) n`, `E(Xₙ^{i}) ∼ (p₁q₂ρ₀αβ/(4γ)) n` and `E(Xₙ^{m}) ∼ (αβ/(4γ)) n`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (Theorem 4.4; §5, the remark after Corollary
5.1)][poznanovic2012asymptotic]. -/
theorem_wanted expect_loops {θ : Params} (hθ : θ.IsValid) :
    ((fun n : ℕ => expect θ n (Motif.count .hairpin)) ~[atTop] fun n : ℕ =>
        (1 + θ.p₁ * θ.q₂ * rho0 θ) * alpha θ * beta θ / (4 * gamma θ) * n) ∧
      ((fun n : ℕ => expect θ n (Motif.count .leftBulge)) ~[atTop] fun n : ℕ =>
        alpha θ ^ 2 * beta θ / (4 * gamma θ) * n) ∧
      ((fun n : ℕ => expect θ n (Motif.count .rightBulge)) ~[atTop] fun n : ℕ =>
        alpha θ ^ 2 * beta θ / (4 * gamma θ) * n) ∧
      ((fun n : ℕ => expect θ n (Motif.count .internal)) ~[atTop] fun n : ℕ =>
        θ.p₁ * θ.q₂ * rho0 θ * alpha θ * beta θ / (4 * gamma θ) * n) ∧
      ((fun n : ℕ => expect θ n (Motif.count .multiBranch)) ~[atTop] fun n : ℕ =>
        alpha θ * beta θ / (4 * gamma θ) * n)

/-- **The mean number of multi-branch loops of a fixed degree.** Let the rule probabilities satisfy
`pᵢ + qᵢ = 1` and `pᵢ, qᵢ > 0` for `i = 1, 2, 3`, let `r ≥ 2`, let `Xₙ^{m,r}` be the number of
multi-branch loops of degree `r` (with `r + 1` base pairs) in a random secondary structure with `n`
nucleotides drawn from the grammar, and let `ρ₀` be the smallest positive root of
`R(z) = (1 - p₁q₂z)² (1 - p₃z²) - 4p₂q₁q₂q₃z³`. Then
`E(Xₙ^{m,r}) ∼ (p₁^{r-2} q₂^{r-2} ρ₀^{r-2} (1 - p₁q₂ρ₀)(1 - p₃ρ₀²) /
(4 (1 + p₁q₂ρ₀)^{r-1} (3 - p₁q₂ρ₀ - p₃ρ₀² - p₁p₃q₂ρ₀³))) n`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§4.4, Theorem 4.5)][poznanovic2012asymptotic]. -/
theorem_wanted expect_multiBranchCount {θ : Params} (hθ : θ.IsValid) {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ => expect θ n (multiBranchCount r)) ~[atTop] fun n : ℕ =>
      θ.p₁ ^ (r - 2) * θ.q₂ ^ (r - 2) * rho0 θ ^ (r - 2) * (1 - θ.p₁ * θ.q₂ * rho0 θ) *
          (1 - θ.p₃ * rho0 θ ^ 2) /
        (4 * (1 + θ.p₁ * θ.q₂ * rho0 θ) ^ (r - 1) *
          (3 - θ.p₁ * θ.q₂ * rho0 θ - θ.p₃ * rho0 θ ^ 2 - θ.p₁ * θ.p₃ * θ.q₂ * rho0 θ ^ 3)) * n

/-- **Relations between the mean motif counts.** Let the rule probabilities satisfy `pᵢ + qᵢ = 1`
and `pᵢ, qᵢ > 0` for `i = 1, 2, 3`, and let `Xₙ^{hel}`, `Xₙ^{hp}`, `Xₙ^{lb}`, `Xₙ^{rb}`, `Xₙ^{i}`,
`Xₙ^{m}` and `Xₙ^{m,r}` be the numbers of helices, hairpin loops, left bulges, right bulges,
internal loops, multi-branch loops and multi-branch loops of degree `r` in a random secondary
structure with `n` nucleotides drawn from the grammar. Then `E(Xₙ^{lb}) = E(Xₙ^{rb})` for every
`n`; as `n → ∞`, `E(Xₙ^{m}) ∼ E(Xₙ^{hel})/4`, `E(Xₙ^{hp}) ∼ E(Xₙ^{i}) + E(Xₙ^{m})` and
`E(Xₙ^{m}) ∼ E(Xₙ^{lb}) + E(Xₙ^{i})`; and for every `r ≥ 2` there is a `c < 1/2` with
`E(Xₙ^{m,r+1}) ≤ c E(Xₙ^{m,r})` for all large `n`.

Source: [S. Poznanović and C. E. Heitsch, *Asymptotic distribution of motifs in a stochastic
context-free grammar model of RNA folding* (§2, Corollary; §5, Corollary
5.1)][poznanovic2012asymptotic]. -/
theorem_wanted motif_mean_relations {θ : Params} (hθ : θ.IsValid) :
    (∀ n : ℕ, expect θ n (Motif.count .leftBulge) = expect θ n (Motif.count .rightBulge)) ∧
      ((fun n : ℕ => expect θ n (Motif.count .multiBranch)) ~[atTop] fun n : ℕ =>
        expect θ n helices / 4) ∧
      ((fun n : ℕ => expect θ n (Motif.count .hairpin)) ~[atTop] fun n : ℕ =>
        expect θ n (Motif.count .internal) + expect θ n (Motif.count .multiBranch)) ∧
      ((fun n : ℕ => expect θ n (Motif.count .multiBranch)) ~[atTop] fun n : ℕ =>
        expect θ n (Motif.count .leftBulge) + expect θ n (Motif.count .internal)) ∧
      ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, c < 1 / 2 ∧
        ∀ᶠ n : ℕ in atTop,
          expect θ n (multiBranchCount (r + 1)) ≤ c * expect θ n (multiBranchCount r)

end WantedExt.Biology.ComputationalBiology.KnudsenHeinMotifsWanted
