/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.AsymmetricGameEquilibria
public import Domains.Biology.Dynamics.ReplicatorMutatorEquilibria
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Internal equilibria of random asymmetric multiplayer games

This module states Duong and Han's results on the number of internal equilibria of a random
asymmetric $d$-player game with $n$ strategies: its mean, its distribution for two strategies, a
universality statement for its mean with two strategies, and a comparison with symmetric games.
The games and their internal equilibria are those of
`Domains.Biology.Dynamics.AsymmetricGameEquilibria`; symmetric
two-strategy games use `replicatorMutatorField` of the module
`Domains.Biology.Dynamics.ReplicatorMutatorEquilibria` with mutation probability $0$; the product of
the pairwise distances of a configuration of zeros is
`MathlibExt.NumberTheory.SchinzelZassenhaus.vandermondeAbs`.

## Main statements

* `internal_equilibria_of_random_asymmetric_games`: the mean, the two-strategy distribution for
  Gaussian payoff differences, the universality of the two-strategy mean and the comparison with
  symmetric games.

## Implementation notes

* Numbers of equilibria and of roots are counted with `Set.ncard`, so an outcome with infinitely
  many counts as $0$.
* Expectations of these counts are lower Lebesgue integrals in $[0, \infty]$, and the
  universality statement compares the real number they give.
* The distribution formulas use the real parts of the elementary symmetric polynomials of the
  configuration of zeros; these polynomials are real.
* The source's Theorem 3.2 (variance asymptotics and a central limit theorem, which its proof
  derives from its Lemma 2.1) is not stated, and neither is the formula of its Theorem 3.3 for an
  arbitrary joint density of the aggregated payoff differences.

## References

* [M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
  (§2, Theorems 3.1, 3.3, 3.4 and 4.1, and §4, (19)–(20))][duonghan2024random].
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace WantedExt.Biology.Dynamics.AsymmetricGameEquilibriaWanted

open Domains.Biology.Dynamics.AsymmetricGameEquilibria
open Domains.Biology.Dynamics.ReplicatorMutator (replicatorMutatorField)
open MathlibExt.NumberTheory.SchinzelZassenhaus (vandermondeAbs)

/-- **Statistics of the number of internal equilibria of random asymmetric multiplayer games.**
An infinite population plays $d$-player games with $n$
strategies $0, \dots, n - 1$, where $d \ge 2$ and $n \ge 2$. A focal player using strategy $i$
whose $d - 1$ co-players use, in their order, the strategies $s = (s_1, \dots, s_{d-1})$ receives
the payoff $\alpha_i(s)$; its fitness at strategy frequencies $x$ is
$\pi_i(x) = \sum_s \alpha_i(s)\, x_{s_1} \cdots x_{s_{d-1}}$, and an internal equilibrium is a
state with all frequencies in $(0, 1)$, summing to $1$, at which the replicator dynamics
$\dot x_i = x_i(\pi_i - \langle \pi \rangle)$ rest. The payoffs are random variables on a
probability space, $\mathcal N$ is the number of internal equilibria, counted as $0$ when there
are infinitely many, and $\mathbb E$ is the expectation.

**(Mean.)** If the payoff differences $\alpha_i(s) - \alpha_{n-1}(s)$, for the strategies
$i < n - 1$ and all orderings $s$, are independent standard Gaussian, then
$\mathbb E(\mathcal N) = 2^{-(n-1)}(d-1)^{(n-1)/2}$.

**(Distribution, $n = 2$.)** Let $N = d - 1$, $\delta_i = \binom{N}{i}$, and let $b_k$ be the sum
of the payoff differences $\alpha_0(s) - \alpha_1(s)$ over the orderings $s$ in which exactly $k$
co-players use strategy $0$; the internal equilibria correspond to the positive roots of
$P = \sum_{k=0}^{N} b_k Y^k$. For $m, k \ge 0$ with $m + 2k \le N$, let $l = N - m - 2k$; for
$x \in (0, \infty)^m$, $y \in (-\infty, 0)^l$, $r \in (0, \infty)^k$ and $\theta \in (0, \pi)^k$,
let $z$ be the family of the $N$ numbers $x_1, \dots, x_m$, $y_1, \dots, y_l$ and
$r_j e^{\pm i\theta_j}$ for $1 \le j \le k$, let $\sigma_0 = 1, \sigma_1, \dots, \sigma_N$ be its
elementary symmetric polynomials, which are real, and let $\Delta = \prod_{i<j} |z_i - z_j|$. If
the payoff differences $\alpha_0(s) - \alpha_1(s)$ over all orderings $s$ are independent standard
Gaussian, then the probability that $P$ has degree $N$, does not vanish at $0$, and has $m$
positive and $l$ negative roots, counted with multiplicity, and $2k$ non-real roots, is

$$p_{m,2k,l} = \frac{2^k}{m!\,k!\,l!}\,
\frac{\Gamma(d/2)}{\pi^{d/2} \prod_{i=0}^{N} \delta_i^{1/2}}
\int r_1 \cdots r_k \Big(\sum_{i=0}^{N} \frac{\sigma_i^2}{\delta_i}\Big)^{-d/2} \Delta
\, d\theta\, dr\, dy\, dx,$$

the integral running over $(0, \infty)^m \times (-\infty, 0)^l \times (0, \infty)^k \times
(0, \pi)^k$, and for $0 \le m \le N$ the probability that there are exactly $m$ internal
equilibria is $p_m = \sum_{k=0}^{\lfloor (N-m)/2 \rfloor} p_{m,2k,N-m-2k}$.

**(Universality, $n = 2$.)** For every $\varepsilon > 0$ there is $c > 0$ such that for every $M$
there is $C$ with
$\big|\mathbb E(\mathcal N) - \frac12 \sqrt{d - 1}\big| \le C (d - 1)^{1/2 - c}$ for every
$d \ge 2$ and every two-strategy $d$-player game whose normalized aggregated payoff differences
$\xi_k = b_k / \binom{d-1}{k}^{1/2}$, $0 \le k \le d - 1$, are independent with mean $0$,
variance $1$ and $\mathbb E|\xi_k|^{2+\varepsilon} \le M$.

**(Symmetry increases diversity.)** Let $a_0, \dots, a_m$ be real numbers with $a_i = a_{m-i}$
such that $\sum_{i=0}^{m} a_i^2 X^i$ has $m$ real roots, counted with multiplicity, and let
$\xi_0, \dots, \xi_m$ be independent standard Gaussian. Then the expected number of positive roots
of $\sum_{i=0}^{m} a_i \xi_i y^i$ is at least $\sqrt m / 2$, with equality for
$a_i = \binom{m}{i}^{1/2}$. In a symmetric two-strategy $d$-player game, $d \ge 2$, a focal
player of strategy $0$, respectively $1$, facing $k$ co-players of strategy $0$ receives $u_k$,
respectively $v_k$, and the internal equilibria are the frequencies $x \in (0, 1)$ of strategy $0$
at which
$x(1 - x) \sum_{k=0}^{d-1} \binom{d-1}{k} (u_k - v_k) x^k (1 - x)^{d-1-k}$ vanishes. If
$u_k - v_k$, $0 \le k \le d - 1$, are independent standard Gaussian, the expected number
$\mathbb E(\mathcal N^{\mathrm{sym}})$ of internal equilibria is at least $\frac12 \sqrt{d - 1}$,
the mean for asymmetric two-strategy games, and $\mathbb E(\mathcal N^{\mathrm{sym}}) /
\sqrt{(d - 1)/2} \to 1$ as $d \to \infty$.

The source's Theorem 3.3 also gives a formula for an arbitrary joint density of
$b_0, \dots, b_N$; it is not stated here.

Source: [M. H. Duong and T. A. Han, *Random evolutionary games and random polynomials*
(§2; Theorem 3.1; Theorem 3.3 in the Gaussian case, Theorem C.1 for the meaning of
$p_{m,2k,l}$ and Theorem C.2, (32)–(33); Theorem 3.4; Theorem 4.1; and §4, (19)–(20), which it
credits to Can, Duong and Pham)][duonghan2024random]. Theorem 3.4 assumes finite
$(2+\varepsilon)$-moments with an unspecified constant; Theorem 4.1 takes the $\xi_i$ standard,
independent and identically distributed, with a Gaussian density in its proof; the source's
Theorem 3.2, on the variance and a central limit theorem, is not stated here. -/
public theorem_wanted internal_equilibria_of_random_asymmetric_games :
    -- the mean
    (∀ (d n : ℕ), 2 ≤ d → ∀ (hn : 2 ≤ n) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (α : Ω → Fin n → (Fin (d - 1) → Fin n) → ℝ),
      iIndepFun (fun (p : {i : Fin n // (i : ℕ) < n - 1} × (Fin (d - 1) → Fin n)) ω =>
        α ω p.1 p.2 - α ω ⟨n - 1, by omega⟩ p.2) μ →
      (∀ p : {i : Fin n // (i : ℕ) < n - 1} × (Fin (d - 1) → Fin n),
        HasLaw (fun ω => α ω p.1 p.2 - α ω ⟨n - 1, by omega⟩ p.2) (gaussianReal 0 1) μ) →
      ∫⁻ ω, (numInternalEquilibria (α ω) : ℝ≥0∞) ∂μ =
        ENNReal.ofReal (((d : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) / 2 ^ (n - 1))) ∧
    -- the distribution for two strategies, Gaussian payoff differences
    (∀ d : ℕ, 2 ≤ d → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (α : Ω → Fin 2 → (Fin (d - 1) → Fin 2) → ℝ),
      iIndepFun (fun (s : Fin (d - 1) → Fin 2) ω => α ω 0 s - α ω 1 s) μ →
      (∀ s, HasLaw (fun ω => α ω 0 s - α ω 1 s) (gaussianReal 0 1) μ) →
      let P : Ω → Polynomial ℝ := fun ω =>
        ∑ j ∈ range d, Polynomial.C (aggregatedDifference (α ω) j) * Polynomial.X ^ j
      let p : ℕ → ℕ → ℝ≥0∞ := fun m k =>
        ENNReal.ofReal ((2 : ℝ) ^ k * Real.Gamma ((d : ℝ) / 2) /
            ((m.factorial : ℝ) * k.factorial * (d - 1 - m - 2 * k).factorial *
              (Real.pi ^ ((d : ℝ) / 2) * ∏ i ∈ range d, √((d - 1).choose i : ℝ)))) *
          ∫⁻ v in (Set.univ.pi fun _ : Fin m => Set.Ioi (0 : ℝ)) ×ˢ
              (Set.univ.pi fun _ : Fin (d - 1 - m - 2 * k) => Set.Iio (0 : ℝ)) ×ˢ
              (Set.univ.pi fun _ : Fin k => Set.Ioi (0 : ℝ)) ×ˢ
              (Set.univ.pi fun _ : Fin k => Set.Ioo 0 Real.pi),
            ENNReal.ofReal ((∏ j, v.2.2.1 j) *
              (∑ i ∈ range d,
                ((univ.val.map (zeroConfiguration v.1 v.2.1 v.2.2.1 v.2.2.2)).esymm i).re ^ 2 /
                  ((d - 1).choose i : ℝ)) ^ (-(d : ℝ) / 2) *
              vandermondeAbs (zeroConfiguration v.1 v.2.1 v.2.2.1 v.2.2.2))
      (∀ m k : ℕ, m + 2 * k ≤ d - 1 →
        μ {ω | (P ω).natDegree = d - 1 ∧ (P ω).coeff 0 ≠ 0 ∧
          (P ω).roots.countP (0 < ·) = m ∧ (P ω).roots.countP (· < 0) = d - 1 - m - 2 * k} =
          p m k) ∧
      ∀ m ≤ d - 1, μ {ω | numInternalEquilibria (α ω) = m} =
        ∑ k ∈ range ((d - 1 - m) / 2 + 1), p m k) ∧
    -- universality of the two-strategy mean
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (α : Ω → Fin 2 → (Fin (d - 1) → Fin 2) → ℝ),
      let ξ : Fin d → Ω → ℝ := fun k ω => aggregatedDifference (α ω) k / √((d - 1).choose k : ℝ)
      iIndepFun ξ μ → (∀ k, MemLp (ξ k) (ENNReal.ofReal (2 + ε)) μ) → (∀ k, μ[ξ k] = 0) →
      (∀ k, μ[fun ω => ξ k ω ^ 2] = 1) → (∀ k, ∫ ω, |ξ k ω| ^ (2 + ε) ∂μ ≤ M) →
      |(∫⁻ ω, (numInternalEquilibria (α ω) : ℝ≥0∞) ∂μ).toReal - √((d : ℝ) - 1) / 2| ≤
        C * ((d : ℝ) - 1) ^ (1 / 2 - c)) ∧
    -- random polynomials with symmetric coefficients
    (∀ (m : ℕ) (a : ℕ → ℝ), (∀ i ≤ m, a i = a (m - i)) →
      (∑ i ∈ range (m + 1), Polynomial.C (a i ^ 2) * Polynomial.X ^ i).roots.card = m →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ξ : Fin (m + 1) → Ω → ℝ),
      iIndepFun ξ μ → (∀ i, HasLaw (ξ i) (gaussianReal 0 1) μ) →
      ENNReal.ofReal (√(m : ℝ) / 2) ≤
        ∫⁻ ω, ({y : ℝ | 0 < y ∧ ∑ i : Fin (m + 1), a i * ξ i ω * y ^ (i : ℕ) = 0}.ncard :
          ℝ≥0∞) ∂μ) ∧
    (∀ (m : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ξ : Fin (m + 1) → Ω → ℝ),
      iIndepFun ξ μ → (∀ i, HasLaw (ξ i) (gaussianReal 0 1) μ) →
      ∫⁻ ω, ({y : ℝ | 0 < y ∧
          ∑ i : Fin (m + 1), √(m.choose i : ℝ) * ξ i ω * y ^ (i : ℕ) = 0}.ncard : ℝ≥0∞) ∂μ =
        ENNReal.ofReal (√(m : ℝ) / 2)) ∧
    -- symmetric two-strategy games
    (∀ d : ℕ, 2 ≤ d → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (u v : ℕ → Ω → ℝ),
      iIndepFun (fun (k : Fin d) ω => u k ω - v k ω) μ →
      (∀ k : Fin d, HasLaw (fun ω => u k ω - v k ω) (gaussianReal 0 1) μ) →
      ENNReal.ofReal (√((d : ℝ) - 1) / 2) ≤
        ∫⁻ ω, ({x : ℝ | x ∈ Set.Ioo 0 1 ∧
          replicatorMutatorField d 0 (fun k => u k ω) (fun k => v k ω) x = 0}.ncard : ℝ≥0∞) ∂μ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (u v : ℕ → Ω → ℝ),
      iIndepFun (fun (k : Fin d) ω => u k ω - v k ω) μ →
      (∀ k : Fin d, HasLaw (fun ω => u k ω - v k ω) (gaussianReal 0 1) μ) →
      |(∫⁻ ω, ({x : ℝ | x ∈ Set.Ioo 0 1 ∧
          replicatorMutatorField d 0 (fun k => u k ω) (fun k => v k ω) x = 0}.ncard : ℝ≥0∞)
            ∂μ).toReal / √(((d : ℝ) - 1) / 2) - 1| ≤ ε)

end WantedExt.Biology.Dynamics.AsymmetricGameEquilibriaWanted
