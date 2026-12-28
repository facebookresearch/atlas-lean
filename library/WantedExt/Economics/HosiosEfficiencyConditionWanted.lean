/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Hosios efficiency condition

This module fixes the random search and matching model of the labor market with free entry of
vacancies and Nash wage bargaining, and states the Hosios condition: an equilibrium tightness
satisfies the planner's steady-state optimality condition exactly when the worker's bargaining
share equals the elasticity of the matching function with respect to unemployment.
-/

set_option autoImplicit false

namespace WantedExt.Economics.HosiosEfficiencyConditionWanted

-- Matching function: C¹, concave, homogeneous of degree one and strictly increasing in each
-- argument on the open positive quadrant, with positive partial derivatives there.
private def IsMatchingFunction (M : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry M) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    ConcaveOn ℝ (Set.Ioi 0 ×ˢ Set.Ioi 0) (Function.uncurry M) ∧
    (∀ t u v : ℝ, 0 < t → 0 < u → 0 < v → M (t * u) (t * v) = t * M u v) ∧
    (∀ v : ℝ, 0 < v → StrictMonoOn (fun u => M u v) (Set.Ioi 0)) ∧
    (∀ u : ℝ, 0 < u → StrictMonoOn (fun v => M u v) (Set.Ioi 0)) ∧
    ∀ u v : ℝ, 0 < u → 0 < v →
      0 < deriv (fun u' => M u' v) u ∧ 0 < deriv (fun v' => M u v') v

-- Vacancy filling rate q(θ) = M(1/θ, 1).
private noncomputable def fillRate (M : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  M (1 / θ) 1

-- Matching elasticity η(θ) = -θ q'(θ) / q(θ).
private noncomputable def matchingElasticity (M : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(θ * deriv (fillRate M) θ / fillRate M θ)

-- Equilibrium tightness: θ > 0 satisfying the job-creation condition.
private noncomputable def IsEquilibriumTightness (M : ℝ → ℝ → ℝ) (β y z c r δ θ : ℝ) : Prop :=
  0 < θ ∧ (1 - β) * (y - z) = c / fillRate M θ * (r + δ + β * θ * fillRate M θ)

-- Planner steady-state tightness: θ > 0 satisfying the planner's steady-state optimality
-- condition.
private noncomputable def IsPlannerSteadyStateTightness (M : ℝ → ℝ → ℝ) (y z c r δ θ : ℝ) :
    Prop :=
  0 < θ ∧ (1 - matchingElasticity M θ) * (y - z) =
    c / fillRate M θ * (r + δ + matchingElasticity M θ * θ * fillRate M θ)

-- Cobb–Douglas matching function A u^η v^(1-η).
private noncomputable def cobbDouglas (A η : ℝ) (u v : ℝ) : ℝ :=
  A * u ^ η * v ^ (1 - η)

/-- **Hosios efficiency condition for search and matching markets.**

Arthur J. Hosios, *On the Efficiency of Matching and Related Models of Search and Unemployment*,
The Review of Economic Studies 57(2), 1990, https://doi.org/10.2307/2297382 (Sections 2–3, the
efficiency condition from the comparison of steady states; not read; unverified) states that search
equilibrium is efficient exactly when the worker's bargaining share equals the elasticity of the
matching function with respect to unemployment, and Christopher A. Pissarides, Equilibrium
Unemployment Theory, 2nd edition, MIT Press, 2000 (Chapter 8, the continuous-time planner problem
with discounting; not read; unverified) states that the same condition gives efficiency in the
continuous-time model with discounting. The statement to prove here:

In the random search and matching model of the labor market, a matching function is a map
$M : \mathbb{R}^2 \to \mathbb{R}$, $M(u, v)$ being the flow of matches at unemployment $u$ and
vacancies $v$, that on the open positive quadrant is continuously differentiable, concave,
homogeneous of degree one ($M(tu, tv) = t M(u, v)$ for $t, u, v > 0$), strictly increasing in
each argument, and has positive partial derivatives $M_u, M_v > 0$. At tightness $\theta$ the
vacancy filling rate is $q(\theta) = M(1/\theta, 1)$ and the matching elasticity is
$\eta(\theta) = -\theta q'(\theta) / q(\theta)$. Let $\beta$ be the worker's bargaining share,
$y$ the output of a filled job, $z$ the flow value of unemployment, $c$ the flow cost of a
vacancy, $r$ the discount rate and $\delta$ the separation rate, with $0 < \beta < 1$, $z < y$
and $c, r, \delta > 0$. An equilibrium tightness is a $\theta > 0$ satisfying the job-creation
condition $(1 - \beta)(y - z) = \frac{c}{q(\theta)} \big( r + \delta + \beta \theta q(\theta)
\big)$. A planner steady-state tightness is a $\theta > 0$ satisfying the planner's steady-state
optimality condition $(1 - \eta(\theta))(y - z) = \frac{c}{q(\theta)} \big( r + \delta +
\eta(\theta) \theta q(\theta) \big)$.

Then:

1. for every matching function $M$ and every equilibrium tightness $\theta^*$ of $M$, the
   tightness $\theta^*$ is a planner steady-state tightness of $M$ if and only if
   $\beta = \eta(\theta^*)$;
2. for the Cobb–Douglas matching function $M(u, v) = A u^{\eta} v^{1 - \eta}$ with $A > 0$ and
   $0 < \eta < 1$, there is exactly one equilibrium tightness and exactly one planner
   steady-state tightness, and for any equilibrium tightness $\theta_1$ and any planner
   steady-state tightness $\theta_2$ one has $\theta_1 = \theta_2$ if and only if $\beta = \eta$.

Sources: Arthur J. Hosios, *On the Efficiency of Matching and Related Models of Search and
Unemployment*, The Review of Economic Studies 57(2), 1990, https://doi.org/10.2307/2297382,
Sections 2–3 (the efficiency condition from the comparison of steady states) (not read;
unverified); Christopher A. Pissarides, Equilibrium Unemployment Theory, 2nd edition, MIT Press,
2000, Chapter 8 (the continuous-time planner problem with discounting) (not read; unverified). -/
public theorem_wanted hosios_efficiency (β y z c r δ : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hzy : z < y) (hc : 0 < c) (hr : 0 < r) (hδ : 0 < δ) :
    (∀ (M : ℝ → ℝ → ℝ) (θ : ℝ), IsMatchingFunction M → IsEquilibriumTightness M β y z c r δ θ →
      (IsPlannerSteadyStateTightness M y z c r δ θ ↔ β = matchingElasticity M θ)) ∧
      ∀ A η : ℝ, 0 < A → 0 < η → η < 1 →
        (∃! θ : ℝ, IsEquilibriumTightness (cobbDouglas A η) β y z c r δ θ) ∧
        (∃! θ : ℝ, IsPlannerSteadyStateTightness (cobbDouglas A η) y z c r δ θ) ∧
        ∀ θ₁ θ₂ : ℝ, IsEquilibriumTightness (cobbDouglas A η) β y z c r δ θ₁ →
          IsPlannerSteadyStateTightness (cobbDouglas A η) y z c r δ θ₂ → (θ₁ = θ₂ ↔ β = η)

end WantedExt.Economics.HosiosEfficiencyConditionWanted
