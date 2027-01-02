/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ClusterPt
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

namespace WantedExt.Analysis.PrescribedZerosSplittingWanted

/-- **Splitting prescribed zeros between a boundary product and an entire factor.** Let
$U \subsetneq \mathbb{C}$ be open, with complement $C = \mathbb{C} \setminus U$ and distance
$d(z) = \inf_{w \in C} |z - w|$. Let $(a_n)$ list prescribed zeros in $U$, each distinct point
repeated finitely often, and suppose the distinct points have no accumulation point in $U$.
Split the list by the strict cutoff $d(a) < 1/(1+|a|)$: points satisfying it go to the first
part, the rest to the second, with all occurrences of each point going together.

If the first part is infinite, then for every subsequence $(b_j)$ drawn from it there are
nearest points $p_j \in C$ with $|b_j - p_j| = d(b_j) \to 0$, and on every nonempty compact
$K \subset U$ the quotients $(b_j - p_j)/(z - p_j)$ tend to zero uniformly in $z \in K$, with
$\sup_{z \in K} |(b_j-p_j)/(z-p_j)| \le d(b_j)/\min_{K} d \to 0$.

If the second part is infinite, then for every subsequence $(c_j)$ drawn from it the moduli
$|c_j|$ tend to infinity, so the subsequence has no accumulation point even in the whole plane,
as required for the entire factor.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10
(November 5, 2026), §8.2.3, proof of Theorem 8.2.7, pp. 205–206.
https://www.jirka.org/ca/ca.pdf#page=205 https://www.jirka.org/ca/ca.pdf#page=206 -/
theorem_wanted prescribed_zeros_splitting
    (U : Set ℂ) (hU : IsOpen U) (hne : U ≠ Set.univ)
    (a : ℕ → ℂ) (hmem : ∀ n, a n ∈ U)
    (hacc : ∀ x ∈ U, ¬ AccPt x (Filter.principal (Set.range a)))
    (hfin : ∀ x, Set.Finite {n | a n = x}) :
    (∀ b : ℕ → ℂ, (∃ e : ℕ → ℕ, StrictMono e ∧ b = a ∘ e ∧
        ∀ n, Metric.infDist (b n) Uᶜ < 1 / (1 + ‖b n‖)) →
      ∃ p : ℕ → ℂ, (∀ n, p n ∈ Uᶜ ∧ Metric.infDist (b n) Uᶜ = dist (b n) (p n)) ∧
        Filter.Tendsto (fun n => ‖b n - p n‖) Filter.atTop (nhds 0) ∧
        ∀ K : Set ℂ, IsCompact K → K.Nonempty → K ⊆ U →
          ∃ δ : ℝ, 0 < δ ∧ (∀ z ∈ K, δ ≤ Metric.infDist z Uᶜ) ∧
            (∃ z₀ ∈ K, Metric.infDist z₀ Uᶜ = δ) ∧
            (∀ n z, z ∈ K → ‖(b n - p n) / (z - p n)‖ ≤ Metric.infDist (b n) Uᶜ / δ) ∧
            Filter.Tendsto (fun n => Metric.infDist (b n) Uᶜ / δ) Filter.atTop (nhds 0)) ∧
    (∀ c : ℕ → ℂ, (∃ e : ℕ → ℕ, StrictMono e ∧ c = a ∘ e ∧
        ∀ n, ¬ Metric.infDist (c n) Uᶜ < 1 / (1 + ‖c n‖)) →
      Filter.Tendsto (fun n => ‖c n‖) Filter.atTop Filter.atTop ∧
        ∀ x : ℂ, ¬ AccPt x (Filter.principal (Set.range c)))

end WantedExt.Analysis.PrescribedZerosSplittingWanted
