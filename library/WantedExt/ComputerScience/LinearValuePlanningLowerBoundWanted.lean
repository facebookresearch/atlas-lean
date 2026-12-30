/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.ComputerScience.LinearValuePlanning

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace WantedExt.ComputerScience.LinearValuePlanningLowerBoundWanted

universe u

/-- **Planning lower bound under linear realizability of the optimal state values.**
For every $d\ge 1$ and every randomized, memoryful local planner using at most
$\beta$ simulator queries per call, there is a deterministic undiscounted
total-cost instance on $\{-1,0,1\}^d$ with $A=\Theta(d)$ actions,
$A\le 2d+1$, and diameter $\Theta(d)$. Its optimal reward value satisfies
$v^\star(s)=\langle\varphi(s),\theta^\star\rangle\in[-2,0]$ at every state,
with $d+1$ features, $\|\varphi(s)\|_2=O(1)$, and
$\|\theta^\star\|_2=O(\sqrt d)$. At the fixed origin the planner's expected
total-cost excess is at least
$\frac12\bigl(\lfloor 2^{(d-1)}/(d(\beta+1))\rfloor-1\bigr)$.
An excess at most $1/2$ requires $\beta=\Omega(2^{\min\{d,A/2\}}/d)$.

Source: G. Weisz, P. Amortila, B. Janzer, Y. Abbasi-Yadkori, N. Jiang and
Cs. Szepesvári, “On Query-efficient Planning in MDPs under Linear
Realizability of the Optimal State-value Function,” Conference on Learning
Theory (COLT 2021), Proceedings of Machine Learning Research 134 (2021),
4355–4385, §2, §2.1, §2.2, Theorem 3.1 and Appendix B (the construction and
the explicit inequality); also arXiv:2102.02049. -/
theorem_wanted linearValuePlanningLowerBound :
    ∃ (Cφ Cθ c : ℝ) (K d₀ : ℕ),
      0 < Cφ ∧ 0 < Cθ ∧ 0 < c ∧ 0 < K ∧
      ∀ (d β : ℕ), 1 ≤ d →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω),
      IsProbabilityMeasure μ →
      ∀ P : (k : ℕ) → LocalPlanner Ω d k,
      ∃ (k : ℕ) (M : Instance d k) (D : ℕ)
        (θ : FeatureSpace d) (v : Grid d → ℝ),
        k + 1 ≤ 2 * d + 1 ∧ d ≤ K * (k + 1) ∧
        IsLeast {b : ℕ | ∀ x y : Grid d, ∃ w : List (Fin (k + 1)),
          w.length ≤ b ∧ w.foldl M.transition x = y} D ∧
        d ≤ K * D ∧ D ≤ K * d ∧
        ‖θ‖ ≤ Cθ * Real.sqrt (d : ℝ) ∧
        (∀ s : Grid d,
          ‖M.feature s‖ ≤ Cφ ∧
          v s ∈ Set.Icc (-2 : ℝ) 0 ∧
          optimalCost M s = ENNReal.ofReal (-(v s)) ∧
          v s = ⟪M.feature s, θ⟫_ℝ) ∧
        (let δ := plannerCost μ M (P k) β (0 : Grid d) - optimalCost M (0 : Grid d)
         let q : ℕ := 2 ^ (d - 1) / (d * (β + 1))
         ENNReal.ofReal (((q : ℝ) - 1) / 2) ≤ δ ∧
         (d₀ ≤ d → δ ≤ (1 / 2 : ℝ≥0∞) →
           c * (2 : ℝ) ^ (min (d : ℝ) (((k : ℝ) + 1) / 2)) / (d : ℝ) ≤ (β : ℝ)))

end WantedExt.ComputerScience.LinearValuePlanningLowerBoundWanted
