/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Sets.Opens
public import MathlibExt.Analysis.HausdorffMoments
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Real analyticity by multi-index power series

The partial sums are ordered by total degree. This definition does not assume unconditional
summability or use a formal multilinear series.
-/

@[expose] public section

open Filter Topology
open MathlibExt.Analysis.HausdorffMomentsWanted.Analysis (monomial)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Real-analytic functions on open subsets of $\mathbb{R}^n$.** For $n \ge 1$ and open
$\Omega \subseteq \mathbb{R}^n$, a function $u : \Omega \to \mathbb{R}$ belongs to
$C^\omega(\Omega)$ if each $x_0 \in \Omega$ admits a radius $r > 0$ and real coefficients
$c_\alpha$ indexed by $\alpha \in \mathbb{N}_0^n$ such that $B_r(x_0) \subseteq \Omega$ and,
for every $x$ in that ball, the sums of $c_\alpha (x-x_0)^\alpha$ over
$\sum_i \alpha_i \le k$ tend to $u(x)$ as $k \to \infty$.

Source: [J. K. Hunter, *Notes on Partial Differential Equations*
(18 June 2014, §1.8, p. 11)][hunter2014pde] (not read; unverified). -/
def Real.AnalyticOnByMonomials {n : ℕ+} (Ω : TopologicalSpace.Opens (E n)) (u : Ω → ℝ) : Prop :=
  ∀ x₀ : Ω, ∃ (c : (Fin n → ℕ) → ℝ) (r : ℝ), 0 < r ∧
    ∃ h : Metric.ball (x₀ : E n) r ⊆ (Ω : Set (E n)),
      ∀ x : E n, ∀ hx : x ∈ Metric.ball (x₀ : E n) r,
        Tendsto (fun k : ℕ ↦
          ∑ α ∈ Finset.Iic (fun _ : Fin n ↦ k) with ∑ i, α i ≤ k,
            c α * monomial α (x - x₀)) atTop (𝓝 (u ⟨x, h hx⟩))
