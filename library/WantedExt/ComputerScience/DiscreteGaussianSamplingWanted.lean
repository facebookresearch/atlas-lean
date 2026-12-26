/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Lattice.SmoothingParameter
public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import MathlibExt.ComputerScience.DiscreteGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The discrete Gaussian sampling problem

The discrete Gaussian sampling problem `DGS_φ` asks, given a basis of a lattice `Λ` and a width
`s ≥ φ(Λ)`, for a sample from a distribution statistically close to the discrete Gaussian
`D_{Λ,s}`. The module also states the tail bound for discrete Gaussian samples, the probabilistic
core of Regev's reduction from `GIVP_{2√n φ}` to `DGS_φ`, and the bound on the smoothing parameter
by the last successive minimum.

Sources: O. Regev, "On Lattices, Learning with Errors, Random Linear Codes, and Cryptography",
Journal of the ACM 56(6) (2009), article 34, https://doi.org/10.1145/1568318.1568324; STOC
(2005); C. Gentry, C. Peikert and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New
Cryptographic Constructions", STOC (2008), https://doi.org/10.1145/1374376.1374407.
-/

@[expose] public section

namespace Cslib.Crypto.Lattice

open Cslib.Crypto.DiscreteGaussian Cslib.Crypto.SmoothingParameter
open scoped ENNReal

open Classical in
/-- **Discrete Gaussian sampling problem `DGS_φ`.** In dimension `n`, a lattice is given by a real
basis `b` of Euclidean `n`-space, as its integer span `Λ = Submodule.span ℤ (Set.range b)`. For a
width `s > 0`, the discrete Gaussian `D_{Λ,s}` gives each `x ∈ Λ` probability
`ρ_s(x) / ρ_s(Λ)`, where `ρ_s(x) = exp(-π ‖x‖² / s²)` (`gaussianFunction s 0`) and
`ρ_s(Λ) = ∑_{y ∈ Λ} ρ_s(y)` (`gaussianMass s 0 Λ`). For a function `φ` of the lattice and an
error bound `δ(n)`, the problem has two parts:

* its inputs are the pairs `(b, s)` with `s ≥ φ(Λ)` and `s > 0`, so that `D_{Λ,s}` is defined;
* the acceptable outputs for `(b, s)` are the probability mass functions `P` on Euclidean
  `n`-space within statistical distance `δ(n)` of `D_{Λ,s}`, that is
  `½ ∑_x |P(x) - D_{Λ,s}(x)| ≤ δ(n)`, with `D_{Λ,s}(x) = 0` off `Λ`.

A solution must output a sample from an acceptable distribution. The page's "statistically close"
leaves the error unspecified; here it is the parameter `δ`.

Sources: O. Regev, Journal of the ACM 56(6) (2009), article 34,
https://doi.org/10.1145/1568318.1568324, the problem `DGS_φ` of Corollary 3.16 and Lemma 3.17;
C. Gentry, C. Peikert and V. Vaikuntanathan, STOC (2008),
https://doi.org/10.1145/1374376.1374407. -/
noncomputable def discreteGaussianSampling
    (φ : ∀ n : ℕ, Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    Set (Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) × ℝ) ×
      (Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) → ℝ →
        Set (PMF (EuclideanSpace ℝ (Fin n)))) :=
  ({x | φ n (Submodule.span ℤ (Set.range x.1)) ≤ x.2 ∧ 0 < x.2},
    fun b s => {P | (1 / 2 : ℝ) * ∑' x : EuclideanSpace ℝ (Fin n),
      |(P x).toReal - (if x ∈ Submodule.span ℤ (Set.range b) then
        gaussianFunction s 0 x / (gaussianMass s (0 : EuclideanSpace ℝ (Fin n))
          (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))).toReal
        else 0)| ≤ δ n})

open Classical in
/-- **Tail bound, sampling lemma and smoothing bound for discrete Gaussians** (Regev, Lemma 3.17
and its proof, with the lemmas it cites). For a lattice `Λ` given by a real basis `b` of
Euclidean `n`-space, with smoothing parameter `η_ε(Λ)` (`smoothingParameter`) and last
successive minimum `λ_n(Λ)` (`ZLattice.lastMinimum`):

1. *(Tail bound.)* There are `c > 0` and `n₀` such that, for `n ≥ n₀`, every lattice `Λ` and every
   width `s > 0`, a sample from `D_{Λ,s}` has length greater than `√n s` with probability at most
   `2^{-cn}`: samples have length at most `√n s` except with probability `2^{-Ω(n)}`.
2. *(Sampling lemma.)* There are `c > 0` and `n₀` such that, for `n ≥ n₀`, every lattice `Λ`,
   every `0 < ε ≤ 1/10`, every `φ ≥ √2 η_ε(Λ)` and every width `r ∈ (φ, 2φ]`, the probability is
   at least `1 - 2^{-cn}` that `n²` independent samples from `D_{Λ,r}` contain `n` linearly
   independent vectors and all have length at most `2√n φ`.
3. *(Smoothing bound.)* For `n ≥ 1` and `0 < ε ≤ 1/10`,
   `η_ε(Λ) ≤ √(ln(2n(1 + 1/ε)) / π) · λ_n(Λ)`.

The probabilities are written as Gaussian masses over `Λ` and over `n²`-tuples of lattice points.

Sources: O. Regev, Journal of the ACM 56(6) (2009), article 34,
https://doi.org/10.1145/1568318.1568324, Lemma 3.17 and its proof; the tail bound is
Banaszczyk's (Mathematische Annalen 296 (1993), Lemma 1.5), and the smoothing bound is
D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures",
SIAM Journal on Computing 37(1) (2007), Lemma 3.3. -/
theorem_wanted discreteGaussian_tail_sampling_smoothing :
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ s : ℝ, 0 < s →
        gaussianMass s (0 : EuclideanSpace ℝ (Fin n))
            {x | x ∈ Submodule.span ℤ (Set.range b) ∧ Real.sqrt n * s < ‖x‖} /
            gaussianMass s (0 : EuclideanSpace ℝ (Fin n))
              (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(c * n)))) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ ε φ r : ℝ, 0 < ε → ε ≤ 1 / 10 →
        Real.sqrt 2 * smoothingParameter (Submodule.span ℤ (Set.range b)) ε ≤ φ →
        φ < r → r ≤ 2 * φ →
        ENNReal.ofReal (1 - (2 : ℝ) ^ (-(c * n))) ≤
          ∑' x : Fin (n ^ 2) → Submodule.span ℤ (Set.range b),
            if (∃ ι : Fin n → Fin (n ^ 2),
                LinearIndependent ℝ fun j => ((x (ι j) : EuclideanSpace ℝ (Fin n)))) ∧
              ∀ i, ‖(x i : EuclideanSpace ℝ (Fin n))‖ ≤ 2 * Real.sqrt n * φ then
              ∏ i, ENNReal.ofReal (gaussianFunction r 0 (x i : EuclideanSpace ℝ (Fin n))) /
                gaussianMass r (0 : EuclideanSpace ℝ (Fin n))
                  (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))
            else 0) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
        smoothingParameter (Submodule.span ℤ (Set.range b)) ε ≤
          Real.sqrt (Real.log (2 * n * (1 + 1 / ε)) / Real.pi) *
            ZLattice.lastMinimum (Submodule.span ℤ (Set.range b))

end Cslib.Crypto.Lattice
