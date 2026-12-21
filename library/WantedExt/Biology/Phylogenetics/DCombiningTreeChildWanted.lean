/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.DCombiningTreeChild
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Counting one-component d-combining tree-child networks

The exact number $\mathrm{OTC}^{(d)}_{n,k}$ of one-component $d$-combining tree-child networks with
$n$ leaves and $k$ reticulations, the asymptotics of their number $\mathrm{OTC}^{(d)}_n$ with $n$
leaves, the limit laws of the number of reticulations of a uniformly random one, and the order of
its mean Sackin index. The definitions are in
`Domains.Biology.Phylogenetics.DCombiningTreeChild`.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.DCombiningTreeChild

open Asymptotics Filter Topology
open scoped Nat

/-- **Exact number of one-component $d$-combining tree-child networks.** For $d \ge 2$ and
$0 \le k \le n - 1$, the number of one-component $d$-combining tree-child networks with $n$ leaves
and $k$ reticulations is

$$\mathrm{OTC}^{(d)}_{n,k} = \binom{n}{k}\,\frac{(2n + (d-2)k - 2)!}{(d!)^k\,2^{n-k-1}\,(n-k-1)!}.$$

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 2.1)][chang2024dcombining]. -/
theorem_wanted oneComponentCount_eq {d n k : ℕ} (hd : 2 ≤ d) (hk : k < n) :
    (oneComponentCount d n k : ℚ) =
      n.choose k * (2 * n + (d - 2) * k - 2)! / ((d !) ^ k * 2 ^ (n - k - 1) * (n - k - 1)!)

/-- **Asymptotics of the number of one-component bicombining tree-child networks.**
$\mathrm{OTC}^{(2)}_n \sim \frac{1}{4\pi\sqrt e}\,(n!)^2\,2^n\,e^{2\sqrt n}\,n^{-9/4}$ as
$n \to \infty$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.5 (i))][chang2024dcombining]. -/
theorem_wanted oneComponentTotal_two_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => (oneComponentTotal 2 n : ℝ)) fun n : ℕ =>
      1 / (4 * Real.pi * Real.sqrt (Real.exp 1)) * (n ! : ℝ) ^ 2 * 2 ^ n *
        Real.exp (2 * Real.sqrt n) * (n : ℝ) ^ (-(9 / 4 : ℝ))

/-- **Asymptotics of the number of one-component $3$-combining tree-child networks.**
$\mathrm{OTC}^{(3)}_n \sim I_1(2)\,\mathrm{OTC}^{(3)}_{n,n-1}
\sim \frac{I_1(2)\sqrt 3}{9\pi}\,(n!)^3\left(\frac92\right)^n n^{-3}$ as $n \to \infty$, where
$I_1$ is the modified Bessel function of the first kind (`MetaMathlibExt.modifiedBesselI 1`).

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.5 (ii))][chang2024dcombining]. -/
theorem_wanted oneComponentTotal_three_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => (oneComponentTotal 3 n : ℝ))
        (fun n : ℕ => MetaMathlibExt.modifiedBesselI 1 2 * oneComponentCount 3 n (n - 1)) ∧
      IsEquivalent atTop (fun n : ℕ => (oneComponentTotal 3 n : ℝ)) fun n : ℕ =>
        MetaMathlibExt.modifiedBesselI 1 2 * Real.sqrt 3 / (9 * Real.pi) * (n ! : ℝ) ^ 3 *
          (9 / 2 : ℝ) ^ n * (n : ℝ) ^ (-3 : ℝ)

/-- **Asymptotics of the number of one-component tree-child networks for $d \ge 4$.**
$\mathrm{OTC}^{(d)}_n \sim \mathrm{OTC}^{(d)}_{n,n-1}
\sim \frac{d!}{d^{d-1/2}(2\pi)^{(d-1)/2}}\,(n!)^d\left(\frac{d^d}{d!}\right)^n n^{3(1-d)/2}$ as
$n \to \infty$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.5 (iii))][chang2024dcombining]. -/
theorem_wanted oneComponentTotal_isEquivalent_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    IsEquivalent atTop (fun n : ℕ => (oneComponentTotal d n : ℝ))
        (fun n : ℕ => (oneComponentCount d n (n - 1) : ℝ)) ∧
      IsEquivalent atTop (fun n : ℕ => (oneComponentTotal d n : ℝ)) fun n : ℕ =>
        (d ! : ℝ) / ((d : ℝ) ^ ((d : ℝ) - 1 / 2) * (2 * Real.pi) ^ (((d : ℝ) - 1) / 2)) *
          (n ! : ℝ) ^ d * ((d : ℝ) ^ d / d !) ^ n * (n : ℝ) ^ (3 * (1 - (d : ℝ)) / 2)

/-- **Normal limit law of the number of reticulations, bicombining case.** Let $R^{(2)}_n$ be the
number of reticulations of a one-component bicombining tree-child network with $n$ leaves picked
uniformly at random. Then $(R^{(2)}_n - n + \sqrt n)/(n/4)^{1/4}$ converges in distribution to the
standard normal law $N(0, 1)$, stated here through distribution functions: for every real $x$,
the probability that $(R^{(2)}_n - n + \sqrt n)/(n/4)^{1/4} \le x$ tends to the standard normal
distribution function at $x$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.6 (i))][chang2024dcombining]. -/
theorem_wanted tendsto_reticulationProb_two (x : ℝ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        if ((k : ℝ) - n + Real.sqrt n) / ((n : ℝ) / 4) ^ (1 / 4 : ℝ) ≤ x then
          reticulationProb 2 n k else 0)
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x))

/-- **Bessel limit law of the number of reticulations, $3$-combining case.** Let $R^{(3)}_n$ be the
number of reticulations of a one-component $3$-combining tree-child network with $n$ leaves picked
uniformly at random. Then $n - 1 - R^{(3)}_n$ converges in distribution to the Bessel distribution
$\mathrm{Bessel}(1, 2)$, with
$\mathbb{P}(\mathrm{Bessel}(1, 2) = j) = \frac{1}{I_1(2)\,j!\,(j+1)!}$; for these integer-valued
laws this is stated here as the convergence of $\mathbb{P}(n - 1 - R^{(3)}_n = j)$ for every
$j \ge 0$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.6 (ii))][chang2024dcombining]. -/
theorem_wanted tendsto_deficitProb_three (j : ℕ) :
    Tendsto (fun n : ℕ => deficitProb 3 n j) atTop
      (𝓝 (1 / (MetaMathlibExt.modifiedBesselI 1 2 * j ! * (j + 1)!)))

/-- **Degenerate limit law of the number of reticulations for $d \ge 4$.** Let $R^{(d)}_n$ be the
number of reticulations of a one-component $d$-combining tree-child network with $n$ leaves picked
uniformly at random, $d \ge 4$. Then $n - 1 - R^{(d)}_n$ converges in distribution to the point
mass at $0$; for these integer-valued laws this is stated here as
$\mathbb{P}(R^{(d)}_n = n - 1) \to 1$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 1.6 (iii))][chang2024dcombining]. -/
theorem_wanted tendsto_deficitProb_zero_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    Tendsto (fun n : ℕ => deficitProb d n 0) atTop (𝓝 1)

/-- **The mean Sackin index of a random one-component bicombining network.** The mean Sackin index
of a one-component bicombining tree-child network with $n$ leaves picked uniformly at random is
$\mathbb{E}(S^{(2)}_n) = \Theta(n^{7/4})$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 2.10 (i))][chang2024dcombining]. -/
theorem_wanted expectedSackin_two_isTheta :
    (fun n : ℕ => expectedSackin 2 n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (7 / 4 : ℝ)

/-- **The mean Sackin index of a random one-component network for $d \ge 3$.** For $d \ge 3$, the
mean Sackin index of a one-component $d$-combining tree-child network with $n$ leaves picked
uniformly at random is $\mathbb{E}(S^{(d)}_n) = \Theta(n^2)$.

Source: [Y.-S. Chang, M. Fuchs, H. Liu, M. Wallner and G.-R. Yu, *Enumerative and distributional
results for d-combining tree-child networks* (Theorem 2.10 (ii))][chang2024dcombining]. -/
theorem_wanted expectedSackin_isTheta_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    (fun n : ℕ => expectedSackin d n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ 2

end Domains.Biology.Phylogenetics.DCombiningTreeChild
