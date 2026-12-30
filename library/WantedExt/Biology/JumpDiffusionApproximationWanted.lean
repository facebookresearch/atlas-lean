/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNLLN
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.BrownianMotion.Basic
public import WantedExt.Biology.LocalCommonReactionPathWanted

/-!
# Strong error of a jump-diffusion approximation of a multiscale reaction network

This module states the uniform-in-time bound on the expected ℓ¹ error when one reaction's
Poisson driver is replaced by its clock plus a coupled Brownian motion. The two processes
share all other drivers, but each computes its clocks along its own trajectory.
-/

@[expose] public section

namespace WantedExt.Biology.JumpDiffusionApproximationWanted

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open MathlibExt.Biology.Dynamics.StochasticCRNLLN (reactionVector l1Norm)
open WantedExt.Biology.LocalCommonReactionPathWanted
  (ReactionPath HasFiniteClocks IsUnitPoissonFamily intensityClock)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d R : ℕ}

/-- The Komlós–Major–Tusnády tail condition for the discrepancy between `Y(t) - t` and `W(t)`.
The constants `θ`, `K` and `C` are positive. For every scale `n > 0` and excess `x ≥ 0`, the
`P`-measure of exceeding `C log n + x` anywhere in `[0, δ n]` is at most `K n^(-κ) exp(-θ x)`.
This uses real-valued outer measure (zero for infinite measure); the application takes `P` to
be a probability measure.

Source: [A. Ganguly, D. Altıntan and H. Koeppl, *Jump-Diffusion Approximation of Stochastic
Reaction Dynamics: Error bounds and Algorithms* (Lemma 2.2, p. 7)][ganguly2014jump]. -/
def HasKMTTail (P : Measure Ω) (Y : ℝ≥0 → Ω → ℕ) (W : ℝ≥0 → Ω → ℝ)
    (δ κ θ K C : ℝ) : Prop :=
  0 < θ ∧ 0 < K ∧ 0 < C ∧ ∀ n : ℝ, 0 < n → ∀ x : ℝ, 0 ≤ x →
    P.real {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ δ * n ∧
      C * Real.log n + x < |(Y t ω : ℝ) - t - W t ω|} ≤
      K * n ^ (-κ) * Real.exp (-θ * x)

/-- The two random time-change equations at scale `N`, with reaction exponents `ρ`, scaled
jumps `ν` and nonnegative propensities `rate`. The càdlàg paths `X` and `Z` are in scaled
species units, have measurable evaluations up to null sets and have finite integrated rates.
For each reaction `k` the clock is the nonnegative part of `N^(ρ k)` times the integrated
rate along the given path. Both equations have initial term `X(0)`. At its own clock time `u`,
reaction `k` contributes `ξ k u` times its jump to `X`, and likewise to `Z` except that `Z`
uses the multiplier `u + W u` for reaction `r`. The equations hold almost surely simultaneously
at all nonnegative times.

Source: [A. Ganguly, D. Altıntan and H. Koeppl, *Jump-Diffusion Approximation of Stochastic
Reaction Dynamics: Error bounds and Algorithms* (§2, (2.3) and Theorem 2.3,
pp. 5–8)][ganguly2014jump]. -/
def IsJumpDiffusionPair (P : Measure Ω) (r : Fin R) (ξ : Fin R → ℝ≥0 → Ω → ℕ)
    (W : ℝ≥0 → Ω → ℝ) (rate : Fin R → (Fin d → ℝ) → ℝ≥0) (N : ℝ) (ρ : Fin R → ℝ)
    (ν : Fin R → Fin d → ℝ) (X Z : Ω → ReactionPath d) : Prop :=
  let τ (U : Ω → ReactionPath d) (ω : Ω) (k : Fin R) (t : ℝ≥0) :=
    (N ^ ρ k).toNNReal * intensityClock (fun s ↦ rate k (U ω s)) 0 t
  (∀ t, AEMeasurable (fun ω ↦ X ω t) P ∧ AEMeasurable (fun ω ↦ Z ω t) P) ∧
  HasFiniteClocks d R P rate X ∧ HasFiniteClocks d R P rate Z ∧
  ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin d,
    X ω t i = X ω 0 i + ∑ k, (ξ k (τ X ω k t) ω : ℝ) * ν k i ∧
    Z ω t i = X ω 0 i + ((τ Z ω r t : ℝ) + W (τ Z ω r t) ω) * ν r i +
      ∑ k ∈ Finset.univ.erase r, (ξ k (τ Z ω k t) ω : ℝ) * ν k i

/-- **Strong error bound for a single diffusion replacement.** Choose any reaction `r` in a
finite network `G`. Species `i` is measured in units $N^{\alpha_i}$, so the jump `ν N k` is the
product-minus-reactant vector divided coordinatewise by those units. The rate exponent is
$\rho_k = \gamma + \beta_k + \sum_i \nu^-_{ki} \alpha_i$, where `ν⁻` counts reactants.
The nonnegative scaled rates are bounded by `bar` and Lipschitz in ℓ¹ with constants `L`.
Assume the ℓ¹ size of jump `r` is $O(N^{-m})$, with $N^{-m}$ comparable in both directions
to the sum of $N^{-\alpha_i}$ over the species changed by `r` as $N$ tends to infinity.

On a probability space let `ξ` be independent unit Poisson processes with càdlàg paths. The
standard Brownian motion `W` is independent of the other drivers and coupled to `ξ r`: the
absolute discrepancy from its centred process divided by `log (max 2 t)` is almost surely
bounded over all times, and `HasKMTTail` holds with some constants for every `δ, κ > 0`.

For each horizon `T ≥ 0` there exist positive KMT constants `θ, K, C` for `δ = bar r * T`
and `κ = 2` such that the following holds for all real scales $N \ge 1$. For every pair
of solutions `X, Z` in `IsJumpDiffusionPair` the expected ℓ¹ error is finite on `[0, T]` and

$$
\sup_{0 \le t \le T} \mathbb{E}|X^N(t)-Z^N(t)|_1 \le
\exp\!\left(T\sum_k N^{\rho_k}|\nu^N_k|_1 L_k + 2 T N^{\rho_r} L_r |\nu^N_r|_1\right)
\left(C\frac{\log(N^{\rho_r})}{N^m} + \frac{K/\theta}{N^{2\rho_r+m}}\right).
$$

The bound is stated at every time with the same right-hand side, not for the expectation
of a path supremum. The coefficient of the extra centred-Poisson increment term is `2`.

Source: [A. Ganguly, D. Altıntan and H. Koeppl, *Jump-Diffusion Approximation of Stochastic
Reaction Dynamics: Error bounds and Algorithms* (§2, (2.3), Lemmas 2.1–2.2, Theorem 2.3,
(2.6)–(2.10), pp. 5–9)][ganguly2014jump]. -/
public theorem_wanted jumpDiffusion_strongError_le (P : Measure Ω)
    (G : ReactionNetwork (Fin d) (Fin R)) (r : Fin R) (α : Fin d → ℝ) (β : Fin R → ℝ)
    (γ m : ℝ) (rate : Fin R → (Fin d → ℝ) → ℝ≥0) (bar L : Fin R → ℝ≥0)
    (ξ : Fin R → ℝ≥0 → Ω → ℕ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    let ρ (k : Fin R) := γ + β k + ∑ i, (G.src k i : ℝ) * α i
    let ν (N : ℝ) (k : Fin R) (i : Fin d) := reactionVector G k i / N ^ α i
    IsProbabilityMeasure P → IsUnitPoissonFamily P ξ → IsBrownianReal W P →
    IndepFun (fun ω t ↦ W t ω) (fun ω (k : {k // k ≠ r}) t ↦ ξ k.val t ω) P →
    (∀ᵐ ω ∂P, ∃ M : ℝ, ∀ t : ℝ≥0,
      |(ξ r t ω : ℝ) - t - W t ω| ≤ M * Real.log (max 2 (t : ℝ))) →
    (∀ δ κ : ℝ, 0 < δ → 0 < κ → ∃ θ K C, HasKMTTail P (ξ r) W δ κ θ K C) →
    (∀ k x, rate k x ≤ bar k) →
    (∀ k x y, |(rate k x : ℝ) - rate k y| ≤ (L k : ℝ) * l1Norm (x - y)) →
    (fun N : ℝ ↦ l1Norm (ν N r)) =O[atTop] (fun N ↦ N ^ (-m)) →
    (fun N : ℝ ↦ N ^ (-m)) =Θ[atTop]
      (fun N ↦ ∑ i : Fin d with G.prod r i ≠ G.src r i, N ^ (-α i)) →
    ∃ θ K C, HasKMTTail P (ξ r) W ((bar r : ℝ) * T) 2 θ K C ∧
      ∀ N : ℝ, 1 ≤ N → ∀ X Z : Ω → ReactionPath d,
        IsJumpDiffusionPair P r ξ W rate N ρ (ν N) X Z →
        ∀ t : ℝ≥0, t ≤ T →
          Integrable (fun ω ↦ l1Norm (X ω t - Z ω t)) P ∧
          (∫ ω, l1Norm (X ω t - Z ω t) ∂P) ≤
            Real.exp ((T : ℝ) * (∑ k, N ^ ρ k * l1Norm (ν N k) * (L k : ℝ)) +
              2 * (T : ℝ) * N ^ ρ r * (L r : ℝ) * l1Norm (ν N r)) *
            (C * Real.log (N ^ ρ r) / N ^ m + (K / θ) / N ^ (2 * ρ r + m))

end WantedExt.Biology.JumpDiffusionApproximationWanted
