/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hornik's $L^p$ universal approximation theorem

The second statement of `hornik_universal_approximation`, uniform approximation on compact sets
for a continuous activation, already follows from `MetaMathlibExt.universal_approximation`: a
continuous, bounded, nonconstant activation is not a polynomial, and a term with coefficient $0$
gives a network with at least one term.

## References

* [K. Hornik, *Approximation capabilities of multilayer feedforward networks*
  (Theorems 1 and 2)][hornik1991approximation] (not read; unverified)
-/

open MeasureTheory

namespace MathlibExt.Analysis.Approximation

/-- **Hornik's $L^p$ universal approximation theorem.** Let $k \ge 1$ be an integer, let
$1 \le p < \infty$, and let $\mu$ be a finite Borel measure on $\mathbb{R}^k$, with no
compact-support assumption. Let $\psi : \mathbb{R} \to \mathbb{R}$ be Borel measurable and
bounded, and not equal almost everywhere, for Lebesgue measure, to a constant. A finite
single-hidden-layer feedforward network is a function
$g(x) = \sum_{j=1}^{N} \beta_j \psi(a_j \cdot x + \theta_j)$ with $N \ge 1$,
$\beta_j, \theta_j \in \mathbb{R}$ and $a_j \in \mathbb{R}^k$, where $a_j \cdot x$ is the
Euclidean inner product. Hornik states that these networks are dense in $L^p(\mu)$: for every
function $f$ on $\mathbb{R}^k$ that is almost everywhere strongly measurable with
$\int |f|^p \, d\mu < \infty$, and every $\varepsilon > 0$, some network $g$ satisfies
$\left( \int |f - g|^p \, d\mu \right)^{1/p} < \varepsilon$. He also states that if $\psi$ is
moreover continuous, then for every compact $K \subseteq \mathbb{R}^k$, every function $f$ on
$\mathbb{R}^k$ continuous on $K$ and every $\varepsilon > 0$, some network $g$ satisfies
$|f(x) - g(x)| < \varepsilon$ for every $x \in K$; for a continuous $\psi$, not being almost
everywhere constant is the same as being nonconstant. The exponent $p = \infty$ is excluded
from the first statement. When $\mu = 0$, or when $K$ is empty, every network qualifies.

Source: as stated on the repository page `hornik-lp-universal-approximation.md` in the folder
`universal-approximation-and-barron-theory` under
`graph/roadmap/ComputerScience/machine-learning/neural-networks`,
which credits [K. Hornik, *Approximation capabilities of multilayer feedforward networks*
(Theorems 1 and 2)][hornik1991approximation] (not read; unverified). -/
public theorem_wanted hornik_universal_approximation {k : ℕ} (hk : 1 ≤ k) {p : ENNReal}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (μ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsFiniteMeasure μ] {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ t, |ψ t| ≤ C)
    (hψ_const : ¬ ∃ c : ℝ, ψ =ᵐ[volume] fun _ => c) :
    (∀ f : EuclideanSpace ℝ (Fin k) → ℝ, MemLp f p μ → ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (_ : 1 ≤ N) (β θ : Fin N → ℝ) (a : Fin N → EuclideanSpace ℝ (Fin k)),
        eLpNorm (fun x => f x - ∑ j, β j * ψ (inner ℝ (a j) x + θ j)) p μ <
          ENNReal.ofReal ε) ∧
    (Continuous ψ → ∀ K : Set (EuclideanSpace ℝ (Fin k)), IsCompact K →
      ∀ f : EuclideanSpace ℝ (Fin k) → ℝ, ContinuousOn f K → ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (_ : 1 ≤ N) (β θ : Fin N → ℝ) (a : Fin N → EuclideanSpace ℝ (Fin k)),
        ∀ x ∈ K, |f x - ∑ j, β j * ψ (inner ℝ (a j) x + θ j)| < ε)

end MathlibExt.Analysis.Approximation
